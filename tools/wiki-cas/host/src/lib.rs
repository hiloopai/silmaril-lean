//! Runs a wiki-checker wasm under wasmi with a fuel budget and a fixed resource profile.
//!
//! The module bytes must be at most [`MAX_MODULE_BYTES`] and match the expected raw BLAKE3
//! CID. Before wasmi compiles anything, a structural pre-scan refuses a module outside the
//! profile: imports, more than one memory or table, 64-bit or shared memory, or initial sizes
//! over [`MAX_MEMORY_BYTES`] / [`MAX_TABLE_ELEMENTS`]. wasmi then parses with multi-memory and
//! memory64 disabled and its strict structural limits (functions, globals, segments,
//! parameters, average function size) before eager compilation.
//!
//! The module is instantiated alone in a store allowing one instance, one memory of at most
//! [`MAX_MEMORY_BYTES`] and one table of at most [`MAX_TABLE_ELEMENTS`]. A request of at most
//! [`MAX_REQUEST_BYTES`] is copied in through `wiki_alloc`, and `wiki_check` returns a
//! response of at most [`MAX_RESPONSE_BYTES`]. If `wiki_check` traps and `wiki_panic` returns
//! a response, that is the kernel's rejection; every other trap is [`HostError::Trap`], fuel
//! exhaustion is [`HostError::OutOfFuel`], and denied memory or table growth is
//! [`HostError::ResourceExhausted`] (even if the guest went on to answer). None is a verdict.
//!
//! [`Checker::check`] is the admissible path: it returns only exact-input responses
//! ([`Resolution::Exact`]). [`Checker::diagnose`] runs a diagnostic by-name recheck and returns
//! a [`Diagnosis`], which is not a [`Run`].
#![forbid(unsafe_code)]

use std::fmt;

use covalence_lib_cid::{Bdasl, Cid, Codec, HashFn};
use wasmi::{
    CompilationMode, Config, EnforcedLimits, Engine, Linker, Memory, Module, ResourceLimiter,
    Store, TrapCode,
};
use wasmi_core::LimiterError;
use wasmparser::{Encoding, Parser, Payload};
use wiki_arena::Link;
use wiki_arena::request::{CheckResponse, Outcome, Resolution};

/// The longest module a checker may be, in bytes; checked before hashing or parsing.
pub const MAX_MODULE_BYTES: usize = 8 << 20;
/// The most linear memory a checker instance may use: it has exactly one memory, so this is
/// also the aggregate budget.
pub const MAX_MEMORY_BYTES: usize = 1 << 30;
/// The most elements the checker's one table may hold.
pub const MAX_TABLE_ELEMENTS: usize = 1 << 16;
/// The longest request the host writes into the guest, in bytes.
pub const MAX_REQUEST_BYTES: usize = 64 << 20;
/// The longest response the host reads back, in bytes.
pub const MAX_RESPONSE_BYTES: usize = 16 << 20;

const PAGE_BYTES: u64 = 64 << 10;

/// The raw (codec 0x55) BLAKE3 CID of module bytes, as a checkerV1 `code` link names them.
pub fn code_cid(wasm: &[u8]) -> Link {
    Cid::<Bdasl>::of(Codec::Raw, HashFn::Blake3, wasm)
}

/// A diagnostic by-name recheck ([`Resolution::DiagnosticByName`]): its response is about a
/// different environment than the proof names and is never admissible exact-input evidence.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnosis {
    /// The run; its response says `resolution: "diagnosticByName"`.
    pub run: Run,
}

/// A verified, compiled checker module.
#[derive(Debug)]
pub struct Checker {
    engine: Engine,
    module: Module,
    cid: Link,
}

/// One check's response and cost.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Run {
    /// The checkResponseV1 bytes.
    pub response: Vec<u8>,
    /// Fuel used, over both calls when the response came from `wiki_panic`.
    pub fuel_consumed: u64,
    /// Whether the response is a kernel rejection read through `wiki_panic` after a trap.
    pub via_panic: bool,
}

impl Checker {
    /// Verify `wasm` against `expected` and the module profile, then compile it.
    pub fn new(wasm: &[u8], expected: &Link) -> Result<Checker, HostError> {
        if wasm.len() > MAX_MODULE_BYTES {
            return Err(HostError::ModuleTooLarge { len: wasm.len() });
        }
        let actual = code_cid(wasm);
        if actual != *expected {
            return Err(HostError::CidMismatch {
                expected: *expected,
                actual,
            });
        }
        prescan(wasm).map_err(|reason| HostError::ModuleProfile { reason })?;
        let mut config = Config::default();
        config
            .consume_fuel(true)
            .wasm_multi_memory(false)
            .wasm_memory64(false)
            .enforced_limits(EnforcedLimits::strict())
            .compilation_mode(CompilationMode::Eager);
        let engine = Engine::new(&config);
        let module = Module::new(&engine, wasm).map_err(|source| HostError::Instantiate {
            reason: "the module does not compile".into(),
            source: Some(source),
        })?;
        if let Some(import) = module.imports().next() {
            return Err(HostError::ModuleProfile {
                reason: format!("the module imports {}::{}", import.module(), import.name()),
            });
        }
        Ok(Checker {
            engine,
            module,
            cid: actual,
        })
    }

    /// The module's raw BLAKE3 CID.
    pub fn cid(&self) -> &Link {
        &self.cid
    }

    /// Run the exact-input `request` in a fresh instance with `fuel`: the admissible path. A
    /// response that is not [`Resolution::Exact`] is [`HostError::Resolution`], not a run.
    pub fn check(&self, request: &[u8], fuel: u64) -> Result<Run, HostError> {
        self.execute(request, fuel, Resolution::Exact)
    }

    /// Run a [`Resolution::DiagnosticByName`] `request` (see
    /// `CheckRequest::diagnostic_by_name`) in a fresh instance with `fuel`. Any other response
    /// is [`HostError::Resolution`].
    pub fn diagnose(&self, request: &[u8], fuel: u64) -> Result<Diagnosis, HostError> {
        self.execute(request, fuel, Resolution::DiagnosticByName)
            .map(|run| Diagnosis { run })
    }

    fn execute(&self, request: &[u8], fuel: u64, expected: Resolution) -> Result<Run, HostError> {
        if request.len() > MAX_REQUEST_BYTES {
            return Err(HostError::RequestTooLarge { len: request.len() });
        }
        let mut store = Store::new(&self.engine, Limits::default());
        store.limiter(|limits: &mut Limits| limits);
        store.set_fuel(fuel).expect("fuel metering is enabled");
        let result = self.run_in(&mut store, request, fuel, expected);
        // Denied growth voids whatever followed it.
        match store.data().denied {
            Some(resource) => Err(HostError::ResourceExhausted { resource }),
            None => result,
        }
    }

    fn run_in(
        &self,
        mut store: &mut Store<Limits>,
        request: &[u8],
        fuel: u64,
        expected: Resolution,
    ) -> Result<Run, HostError> {
        let trapped = |source: wasmi::Error| match source.as_trap_code() {
            Some(TrapCode::OutOfFuel) => HostError::OutOfFuel { budget: fuel },
            _ => HostError::Trap { source },
        };
        let instance = Linker::<Limits>::new(&self.engine)
            .instantiate_and_start(&mut store, &self.module)
            .map_err(|source| match source.as_trap_code() {
                Some(TrapCode::OutOfFuel) => HostError::OutOfFuel { budget: fuel },
                _ => HostError::Instantiate {
                    reason: "instantiation failed".into(),
                    source: Some(source),
                },
            })?;
        let missing = |what: &str| HostError::Instantiate {
            reason: format!("the module lacks the export {what}"),
            source: None,
        };
        let memory = instance
            .get_memory(&store, "memory")
            .ok_or_else(|| missing("memory"))?;
        let alloc = instance
            .get_typed_func::<i32, i32>(&store, "wiki_alloc")
            .map_err(|_| missing("wiki_alloc(i32) -> i32"))?;
        let wiki_check = instance
            .get_typed_func::<(i32, i32), i64>(&store, "wiki_check")
            .map_err(|_| missing("wiki_check(i32, i32) -> i64"))?;
        let wiki_panic = instance
            .get_typed_func::<(), i64>(&store, "wiki_panic")
            .map_err(|_| missing("wiki_panic() -> i64"))?;
        let len = i32::try_from(request.len())
            .map_err(|_| HostError::RequestTooLarge { len: request.len() })?;
        let ptr = alloc.call(&mut store, len).map_err(trapped)?;
        if ptr == 0 {
            return Err(HostError::BadResponse {
                reason: "wiki_alloc returned 0".into(),
            });
        }
        memory
            .write(&mut store, ptr as u32 as usize, request)
            .map_err(|_| HostError::BadResponse {
                reason: "wiki_alloc returned a buffer outside memory".into(),
            })?;
        let (packed, via_panic) = match wiki_check.call(&mut store, (ptr, len)) {
            Ok(packed) => (packed, false),
            Err(error) if error.as_trap_code() == Some(TrapCode::OutOfFuel) => {
                return Err(HostError::OutOfFuel { budget: fuel });
            }
            Err(error) => match wiki_panic.call(&mut store, ()) {
                Ok(0) => return Err(HostError::Trap { source: error }),
                Ok(packed) => (packed, true),
                Err(second) if second.as_trap_code() == Some(TrapCode::OutOfFuel) => {
                    return Err(HostError::OutOfFuel { budget: fuel });
                }
                Err(_) => return Err(HostError::Trap { source: error }),
            },
        };
        let response = read(store, memory, packed)?;
        let decoded = CheckResponse::decode(&response).map_err(|error| HostError::BadResponse {
            reason: format!("not a checkResponseV1: {error}"),
        })?;
        if decoded.resolution != expected {
            return Err(HostError::Resolution {
                expected,
                found: decoded.resolution,
            });
        }
        if via_panic
            && !matches!(&decoded.outcome, Outcome::Rejected { error } if error.starts_with("kernel: "))
        {
            return Err(HostError::BadResponse {
                reason: "wiki_panic returned something other than a kernel rejection".into(),
            });
        }
        let remaining = store.get_fuel().expect("fuel metering is enabled");
        Ok(Run {
            response,
            fuel_consumed: fuel - remaining,
            via_panic,
        })
    }
}

/// Verify, compile and run an exact-input check in one step.
pub fn run(wasm: &[u8], expected: &Link, request: &[u8], fuel: u64) -> Result<Run, HostError> {
    Checker::new(wasm, expected)?.check(request, fuel)
}

/// The structural profile, checked on section headers before wasmi parses or compiles.
fn prescan(wasm: &[u8]) -> Result<(), String> {
    let (mut tables, mut memories) = (0u64, 0u64);
    for payload in Parser::new(0).parse_all(wasm) {
        match payload.map_err(|error| format!("malformed module: {error}"))? {
            Payload::Version {
                encoding: Encoding::Component,
                ..
            } => return Err("a component, not a core module".into()),
            Payload::ImportSection(section) if section.count() > 0 => {
                return Err(format!("the module has {} imports", section.count()));
            }
            Payload::TableSection(section) => {
                for table in section {
                    let ty = table
                        .map_err(|error| format!("malformed table: {error}"))?
                        .ty;
                    tables += 1;
                    if ty.table64 || ty.initial > MAX_TABLE_ELEMENTS as u64 {
                        return Err(format!(
                            "a table of {} elements is outside the profile",
                            ty.initial
                        ));
                    }
                }
            }
            Payload::MemorySection(section) => {
                for memory in section {
                    let ty = memory.map_err(|error| format!("malformed memory: {error}"))?;
                    memories += 1;
                    let pages = MAX_MEMORY_BYTES as u64 / PAGE_BYTES;
                    if ty.memory64 || ty.shared || ty.page_size_log2.is_some() || ty.initial > pages
                    {
                        return Err(format!(
                            "a memory of {} pages is outside the profile",
                            ty.initial
                        ));
                    }
                }
            }
            _ => {}
        }
    }
    if tables > 1 || memories > 1 {
        return Err(format!(
            "{memories} memories and {tables} tables; the profile allows one of each"
        ));
    }
    Ok(())
}

/// The store's resource limiter: one instance, one memory, one table, and a record of the
/// first growth it denied.
#[derive(Debug, Default)]
struct Limits {
    denied: Option<&'static str>,
}

impl ResourceLimiter for Limits {
    fn memory_growing(
        &mut self,
        _current: usize,
        desired: usize,
        maximum: Option<usize>,
    ) -> Result<bool, LimiterError> {
        if desired > MAX_MEMORY_BYTES {
            self.denied.get_or_insert("memory");
            return Ok(false);
        }
        Ok(maximum.is_none_or(|max| desired <= max))
    }

    fn table_growing(
        &mut self,
        _current: usize,
        desired: usize,
        maximum: Option<usize>,
    ) -> Result<bool, LimiterError> {
        if desired > MAX_TABLE_ELEMENTS {
            self.denied.get_or_insert("table");
            return Ok(false);
        }
        Ok(maximum.is_none_or(|max| desired <= max))
    }

    fn instances(&self) -> usize {
        1
    }

    fn tables(&self) -> usize {
        1
    }

    fn memories(&self) -> usize {
        1
    }
}

fn read(store: &Store<Limits>, memory: Memory, packed: i64) -> Result<Vec<u8>, HostError> {
    let packed = packed as u64;
    let (ptr, len) = ((packed >> 32) as usize, (packed & 0xffff_ffff) as usize);
    if len == 0 {
        return Err(HostError::BadResponse {
            reason: "the checker returned no response".into(),
        });
    }
    if len > MAX_RESPONSE_BYTES {
        return Err(HostError::ResponseTooLarge { len });
    }
    if ptr
        .checked_add(len)
        .is_none_or(|end| end > memory.data_size(store))
    {
        return Err(HostError::BadResponse {
            reason: "the response lies outside memory".into(),
        });
    }
    let mut response = vec![0; len];
    memory
        .read(store, ptr, &mut response)
        .map_err(|_| HostError::BadResponse {
            reason: "the response lies outside memory".into(),
        })?;
    Ok(response)
}

/// Why a check produced no response. None of these is a verdict.
#[derive(Debug)]
#[non_exhaustive]
pub enum HostError {
    /// The module bytes do not hash to the expected CID.
    CidMismatch {
        /// The CID asked for.
        expected: Link,
        /// The CID of the bytes.
        actual: Link,
    },
    /// The module is longer than [`MAX_MODULE_BYTES`]; refused before hashing or parsing.
    ModuleTooLarge {
        /// Its length.
        len: usize,
    },
    /// The module is outside the structural profile (imports, extra memories or tables,
    /// oversized initial memory or table); refused before compilation.
    ModuleProfile {
        /// What is outside the profile.
        reason: String,
    },
    /// The module does not compile, lacks an ABI export or fails to start.
    Instantiate {
        /// What failed.
        reason: String,
        /// The wasmi error, if any.
        source: Option<wasmi::Error>,
    },
    /// The checker trapped without a kernel rejection (a bug, out of memory, stack overflow).
    Trap {
        /// The trap.
        source: wasmi::Error,
    },
    /// The fuel budget ran out.
    OutOfFuel {
        /// The budget.
        budget: u64,
    },
    /// The host denied memory or table growth beyond the profile (at instantiation or
    /// during the run).
    ResourceExhausted {
        /// `"memory"` or `"table"`.
        resource: &'static str,
    },
    /// The request is longer than [`MAX_REQUEST_BYTES`].
    RequestTooLarge {
        /// Its length.
        len: usize,
    },
    /// The response is longer than [`MAX_RESPONSE_BYTES`]; not read.
    ResponseTooLarge {
        /// Its length.
        len: usize,
    },
    /// The response's resolution is not the one asked for: a diagnostic by-name response
    /// from [`Checker::check`], or an exact one from [`Checker::diagnose`].
    Resolution {
        /// The resolution asked for.
        expected: Resolution,
        /// The response's.
        found: Resolution,
    },
    /// The checker returned no valid checkResponseV1.
    BadResponse {
        /// What is wrong.
        reason: String,
    },
}

impl fmt::Display for HostError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            HostError::CidMismatch { expected, actual } => {
                write!(f, "checker module is {actual}, expected {expected}")
            }
            HostError::ModuleTooLarge { len } => write!(
                f,
                "a {len}-byte checker module exceeds the {MAX_MODULE_BYTES}-byte profile"
            ),
            HostError::ModuleProfile { reason } => {
                write!(f, "the checker module is outside the profile: {reason}")
            }
            HostError::Instantiate { reason, .. } => {
                write!(f, "cannot instantiate the checker: {reason}")
            }
            HostError::Trap { source } => write!(f, "the checker trapped: {source}"),
            HostError::OutOfFuel { budget } => write!(f, "the checker used all {budget} fuel"),
            HostError::ResourceExhausted { resource } => {
                write!(f, "the checker's {resource} growth exceeded the profile")
            }
            HostError::RequestTooLarge { len } => write!(
                f,
                "a {len}-byte request exceeds the {MAX_REQUEST_BYTES}-byte profile"
            ),
            HostError::ResponseTooLarge { len } => write!(
                f,
                "a {len}-byte response exceeds the {MAX_RESPONSE_BYTES}-byte profile"
            ),
            HostError::Resolution { expected, found } => write!(
                f,
                "asked for a {expected:?} check, the checker answered {found:?}"
            ),
            HostError::BadResponse { reason } => write!(f, "bad checker response: {reason}"),
        }
    }
}

impl std::error::Error for HostError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            HostError::Instantiate {
                source: Some(source),
                ..
            }
            | HostError::Trap { source } => Some(source),
            _ => None,
        }
    }
}
