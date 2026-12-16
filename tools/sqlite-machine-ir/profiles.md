# SQLite x86 leaves and shared SSA bodies

These are new Silmaril proofs about **Neel Krishnaswami**’s
[typed λ_iter](https://github.com/neel-krishnaswami/ssa-v2/tree/80df7eaef18731316a51ccf036a32b6eb662b033/lean/SSA/Iter).
See the [attribution and permission notice](../../NOTICES/KrishnaswamiSSA/README.md)
and [machine profile, pin and reproduction steps](README.md). The proofs
specialize the [simple SSA profiles](../../docs/projects/databases/sqlite-ssa-simple-profiles.md)
and [call contracts](../../docs/projects/databases/sqlite-ssa-calls.md).
They do not change the upstream calculus or the interpretations of the shared terms.

## Four complete symbol extents

The inventory matches the entire symbol and every instruction boundary
against the pinned ELF. The 12 static sites in these four worked examples
are a subset of the 215,082 classified sites. The x86 theorems use
executable memory premises and work independently of the sweep.

| Amalgamation definition | ELF VA | Bytes | SSA body | Machine theorem |
|---|---|---:|---|---|
| [sqlite3_libversion_number](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L188462) | `0x13820` | 6 | `versionBody` | `Profiles.version_profile` |
| [sqlite3_str_length](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L34112) | `0x10060` | 11 | `lengthBody` | `Profiles.length_profile` |
| [memjrnlFileSize](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L110099) | `0x120b0` | 10 | `fileSizeBody` | `Profiles.size_profile` |
| [pthreadMutexEnter](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L31244) | `0x15590` | 5 | `enterBody` | `Profiles.enter_profile` |

The addresses are relative to the load bias. The first three functions use
position-independent instructions and need no fixed entry PC. The fourth
executes a relative jump and needs an entry PC to identify the PLT offset.

## Checked rewrites

Import [Profiles.Validate](../../Silmaril/Machine/MachineIR/Profiles/Validate.lean).
The namespace is `Silmaril.Machine.MachineIR`.

- `Profiles.version? s` returns a saved PC and evidence that x86 returns
  3054001 in two steps with unchanged memory.
- `Profiles.length? s grants` returns the saved PC, zero-extended result
  and evidence of a four-step null return or a five-step load and return.
  Non-null requires backed bytes and a granted read of four bytes at RDI+24.
- `Profiles.size? s grants` returns the saved PC, written value and proof
  that the four-step machine returns zero and writes the entry snapshot
  from RDI+24 to RSI. A write overlapping code or the saved return slot
  is refused. Complete or partial input/output aliasing is allowed.

Each successful result carries an existence proof for the actual
`Str9FsXN.step` run, RSP advance and preservation of FS, XMM, MXCSR and
GPRs other than RAX and RSP. It includes the equality with the shared
body’s result and, for memory bodies, the **entire projected final heap**.
Exit flags are outside the return observation. The proof checks the
executed instruction slices again after the store using the store frame.
`Leaves.checked_eq` identifies any successful checked SSA run for that
step count and any admitted legacy table with the witness, including flags.

`Profiles.heap` projects machine backing bytes to the simple heap.
`load_scalar` applies only to successful reads. `store_word` uses the
installed octets and the frame outside them. A default byte at an
unbacked address supplies no permission. `SimpleProfiles.Allowed` ensures
that the effective address agrees with nonwrapping offset arithmetic.

## Foreign effects

[Profiles.Imports](../../Silmaril/Machine/MachineIR/Profiles/Imports.lean)
gives a `CallsABI.Model` for the 18 monitored SysV imports.
`Profiles.site_iff` checks the exact target, ABI and prototype from a
function’s allowlist, ordered register arguments, significant reply
bits, event and post-state. An unlisted, ambiguous or mistyped target
cannot supply a site. Other interpreters can use the shared local,
indirect and syscall declarations. This monitor handles only foreign calls.

`Profiles.enter_profile` proves the actual jump and characterizes the
wrapper observation at the resulting PLT state. It is equivalent to the
completed [.lock lift](README.md#completed-imports), with the same actor,
event and post-state. This preserves recursive acquisitions. The caller
must establish resolution, actual callee behavior, resource invariants
and the private footprint. There is no inference that a callee returned
from its name, its prototype or the jump.

## Source obligations

The shared bodies let source and IR proofs compose by equating the same
observations. A C comparison needs live objects, valid effective types,
alignment, access rights and defined conversions.

- The [nChar field](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L21419)
  is unsigned. The machine returns its low 32 bits. The usual
  nonnegative signed-int interpretation also requires a bound or an
  explicit implementation-defined conversion.
- The incoming `sqlite3_file *` must designate an actual
  [MemJournal](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L109857).
  The eight-byte public header alone cannot justify the cast or read.
- [sqlite3_mutex](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L31022)
  has an initialized pthread mutex as its first field in this build.
  Pointer equality does not establish that invariant.

An LLVM comparison must establish initialized, non-poison operands and
results, permitted pointer arithmetic and the relevant alias and
alignment attributes. The sequential memory profile excludes volatile
effects, data races and concurrent observation of intermediate writes.
These theorems do not verify a compiler, a C or LLVM parser, a dynamic
loader or a pthread implementation.

`Profiles.length_layout` identifies the field, offset, scalar type,
object size and alignment in the existing SQLite ABI catalogue. Independently
check the configuration-dependent private layouts with the compiler from
the receipt. This is an external measurement.

```sh
gcc -O2 -g0 -DSQLITE_THREADSAFE=1 -fPIC -fsyntax-only \
  -Icorpus/sqlite/upstream/sqlite-amalgamation-3540100 tools/sqlite-machine-ir/layout.c
```

The [kernel and executable checks](../../Silmaril/Machine/MachineIR/Checks.lean)
cover changed code, missing grants, wrong prototypes, overlap and
protected writes. All public proof headers and proof-producing
validators are included in the [axiom audit](Audit.lean).
