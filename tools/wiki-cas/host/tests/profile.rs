//! The host's resource profile, exercised with tiny hand-assembled modules: a module outside
//! the profile is refused before compilation, and resource exhaustion during a run is a typed
//! error, never a verdict.

use wiki_host::{Checker, HostError, code_cid};

/// The profile's limits, restated so that a change to them is a visible test change.
const MODULE_BYTES: usize = 8 << 20;
const MEMORY_BYTES: usize = 1 << 30;
const REQUEST_BYTES: usize = 64 << 20;
const RESPONSE_BYTES: usize = 16 << 20;
const PAGE: usize = 64 << 10;

const FUEL: u64 = 1_000_000;

fn leb(mut n: u64, out: &mut Vec<u8>) {
    loop {
        let byte = (n & 0x7f) as u8;
        n >>= 7;
        if n == 0 {
            out.push(byte);
            return;
        }
        out.push(byte | 0x80);
    }
}

fn sleb(mut n: i64, out: &mut Vec<u8>) {
    loop {
        let byte = (n & 0x7f) as u8;
        n >>= 7;
        let done = (n == 0 && byte & 0x40 == 0) || (n == -1 && byte & 0x40 != 0);
        out.push(if done { byte } else { byte | 0x80 });
        if done {
            return;
        }
    }
}

fn section(id: u8, items: &[Vec<u8>], out: &mut Vec<u8>) {
    let mut payload = Vec::new();
    leb(items.len() as u64, &mut payload);
    items.iter().for_each(|item| payload.extend(item));
    out.push(id);
    leb(payload.len() as u64, out);
    out.extend(payload);
}

fn name(text: &str) -> Vec<u8> {
    let mut out = Vec::new();
    leb(text.len() as u64, &mut out);
    out.extend(text.as_bytes());
    out
}

/// `limits` for a memory or table: flags 0 (no maximum) and `min`.
fn limits(min: u64) -> Vec<u8> {
    let mut out = vec![0x00];
    leb(min, &mut out);
    out
}

struct Abi {
    /// Initial pages of each memory.
    memories: Vec<u64>,
    /// Initial elements of each funcref table.
    tables: Vec<u64>,
    /// The body of `wiki_check(ptr, len) -> i64`, without `end`.
    check: Vec<u8>,
    /// Bytes of a custom section appended at the end.
    padding: usize,
}

impl Abi {
    fn new(check: Vec<u8>) -> Abi {
        Abi {
            memories: vec![1],
            tables: vec![],
            check,
            padding: 0,
        }
    }

    /// A module exporting `memory`, `wiki_alloc` (always 16), `wiki_check` and `wiki_panic`
    /// (always 0).
    fn wasm(&self) -> Vec<u8> {
        let mut out = b"\0asm\x01\0\0\0".to_vec();
        section(
            1,
            &[
                vec![0x60, 1, 0x7f, 1, 0x7f],
                vec![0x60, 2, 0x7f, 0x7f, 1, 0x7e],
                vec![0x60, 0, 1, 0x7e],
            ],
            &mut out,
        );
        section(3, &[vec![0], vec![1], vec![2]], &mut out);
        if !self.tables.is_empty() {
            let tables: Vec<Vec<u8>> = self
                .tables
                .iter()
                .map(|min| [vec![0x70], limits(*min)].concat())
                .collect();
            section(4, &tables, &mut out);
        }
        let memories: Vec<Vec<u8>> = self.memories.iter().map(|min| limits(*min)).collect();
        section(5, &memories, &mut out);
        let export = |text: &str, kind: u8, index: u8| [name(text), vec![kind, index]].concat();
        section(
            7,
            &[
                export("memory", 2, 0),
                export("wiki_alloc", 0, 0),
                export("wiki_check", 0, 1),
                export("wiki_panic", 0, 2),
            ],
            &mut out,
        );
        let body = |code: &[u8]| {
            let mut body = vec![0]; // no locals
            body.extend(code);
            body.push(0x0b);
            let mut out = Vec::new();
            leb(body.len() as u64, &mut out);
            out.extend(body);
            out
        };
        section(
            10,
            &[body(&[0x41, 16]), body(&self.check), body(&[0x42, 0])],
            &mut out,
        );
        if self.padding > 0 {
            let mut payload = name("padding");
            payload.resize(payload.len() + self.padding, 0);
            out.push(0);
            leb(payload.len() as u64, &mut out);
            out.extend(payload);
        }
        out
    }
}

/// `wiki_check` returning the packed `(0, len)`.
fn returns_len(len: usize) -> Vec<u8> {
    let mut code = vec![0x42];
    sleb(len as i64, &mut code);
    code
}

fn new(wasm: &[u8]) -> Result<Checker, HostError> {
    Checker::new(wasm, &code_cid(wasm))
}

/// The variant name of a host error, from its `Debug` form.
fn kind(error: &HostError) -> String {
    format!("{error:?}")
        .split(|c: char| !c.is_alphanumeric())
        .next()
        .expect("a variant")
        .to_owned()
}

fn refused(wasm: &[u8]) -> String {
    match new(wasm) {
        Ok(_) => panic!("Checker::new accepted a module outside the profile"),
        Err(error) => kind(&error),
    }
}

fn run_error(abi: &Abi, request: &[u8]) -> String {
    let checker = new(&abi.wasm()).expect("the module is inside the profile");
    match checker.check(request, FUEL) {
        Ok(run) => panic!("a run outside the profile gave a response: {run:?}"),
        Err(error) => kind(&error),
    }
}

#[test]
fn a_module_inside_the_profile_runs() {
    // An empty response is a bad response: the module itself is accepted and runs.
    assert_eq!(run_error(&Abi::new(returns_len(0)), b"x"), "BadResponse");
}

#[test]
fn profile_rejects_an_extra_linear_memory() {
    let wasm = Abi {
        memories: vec![0, 0],
        ..Abi::new(returns_len(0))
    }
    .wasm();
    assert_eq!(refused(&wasm), "ModuleProfile");
}

#[test]
fn profile_rejects_an_extra_table() {
    let one = Abi {
        tables: vec![0],
        ..Abi::new(returns_len(0))
    };
    assert_eq!(run_error(&one, b"x"), "BadResponse", "one table is allowed");
    let two = Abi {
        tables: vec![0, 0],
        ..Abi::new(returns_len(0))
    };
    assert_eq!(refused(&two.wasm()), "ModuleProfile");
}

#[test]
fn profile_rejects_an_oversized_module() {
    let abi = Abi::new(returns_len(0));
    let base = abi.wasm().len();
    let at_limit = Abi {
        padding: MODULE_BYTES - base - 16,
        ..Abi::new(returns_len(0))
    }
    .wasm();
    assert!(at_limit.len() <= MODULE_BYTES);
    assert!(new(&at_limit).is_ok(), "a module at the limit compiles");
    let over = Abi {
        padding: MODULE_BYTES + 1,
        ..Abi::new(returns_len(0))
    }
    .wasm();
    assert_eq!(refused(&over), "ModuleTooLarge");
}

#[test]
fn profile_rejects_initial_memory_and_tables_over_the_limits() {
    let memory = Abi {
        memories: vec![(MEMORY_BYTES / PAGE) as u64 + 1],
        ..Abi::new(returns_len(0))
    };
    assert_eq!(refused(&memory.wasm()), "ModuleProfile");
    let table = Abi {
        tables: vec![1 << 20],
        ..Abi::new(returns_len(0))
    };
    assert_eq!(refused(&table.wasm()), "ModuleProfile");
}

#[test]
fn denied_memory_growth_is_resource_exhaustion() {
    // memory.grow by the whole budget (on top of the initial page), drop, return (0, 0).
    let mut code = vec![0x41];
    sleb((MEMORY_BYTES / PAGE) as i64, &mut code);
    code.extend([0x40, 0x00, 0x1a, 0x42, 0x00]);
    assert_eq!(run_error(&Abi::new(code), b"x"), "ResourceExhausted");
}

#[test]
fn denied_table_growth_is_resource_exhaustion() {
    // table.grow(ref.null func, 1 << 20), drop, return (0, 0).
    let mut code = vec![0xd0, 0x70, 0x41];
    sleb(1 << 20, &mut code);
    code.extend([0xfc, 0x0f, 0x00, 0x1a, 0x42, 0x00]);
    let abi = Abi {
        tables: vec![0],
        ..Abi::new(code)
    };
    assert_eq!(run_error(&abi, b"x"), "ResourceExhausted");
}

#[test]
fn profile_rejects_an_oversized_request() {
    let abi = Abi {
        memories: vec![(REQUEST_BYTES / PAGE) as u64 + 2],
        ..Abi::new(returns_len(0))
    };
    assert_eq!(
        run_error(&abi, &vec![0; REQUEST_BYTES + 1]),
        "RequestTooLarge"
    );
}

#[test]
fn profile_rejects_an_oversized_response() {
    let abi = Abi {
        memories: vec![(RESPONSE_BYTES / PAGE) as u64 + 1],
        ..Abi::new(returns_len(RESPONSE_BYTES + 1))
    };
    assert_eq!(run_error(&abi, b"x"), "ResponseTooLarge");
}
