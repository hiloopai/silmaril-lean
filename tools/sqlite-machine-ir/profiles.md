# SQLite x86 leaves and shared SSA bodies

These are new Silmaril proofs about **Neel Krishnaswami**’s
[typed λ_iter](../../Silmaril/SSA/Krishnaswami/Iter/Syntax/Thms.lean) in *ssa-v2*,
revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [attribution and permission notice](../../NOTICES/KrishnaswamiSSA/README.md)
and [machine profile, pin and reproduction steps](README.md). The proofs
specialize the [simple SSA profiles](../../docs/projects/databases/sqlite-ssa-simple-profiles.md)
and [call contracts](../../docs/projects/databases/sqlite-ssa-calls.md).
They do not change the upstream calculus or the interpretations of the shared terms.
The [C2](../../docs/projects/databases/sqlite-c-lifting.md),
[LLVM](../../docs/projects/databases/sqlite-llvm-lifting.md) and
[MLIR](../../docs/projects/databases/sqlite-mlir.md) guides describe
their respective inputs. GCC produced the library. Clang emitted LLVM
IR separately from the same amalgamation.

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

## Typed and void-pointer entries

Import [Typed.Thms](../../Silmaril/Machine/MachineIR/Typed/Thms.lean).
The following names are relative to `Silmaril.Machine.MachineIR.Typed`.
These checks cover the **same four** symbol extents. They connect the
register arguments to Krishnaswami's typed terms, the selected Clang
forms and the executable MLIR bodies.

| Leaf | Theorem | Observation under the machine premises |
|---|---|---|
| `.version` | `version_views` | EAX is 3054001. No objects or permissions are needed. |
| `.length` | `length_views` | EAX is zero on null or the 32 bits of `nChar`. The heap is unchanged. |
| `.size` | `size_views` | EAX is zero. The output receives the entry value of `endpoint.iOffset`. The entire final byte heap agrees. |
| `.enter` | `enter_views` | The tail jump reaches the lock PLT. A completed call in each view is equivalent to the same lock lift, including actor, event and final state. |

### Choosing a body and supplying evidence

1. Choose a `Leaf`. [`Leaf.required` and `Leaf.layouts`](../../Silmaril/Machine/MachineIR/Typed/Defs.lean)
   give its canonical nominal body and partial record descriptions.
   `canonical` proves they pass `Fits`. The caller can extend the
   declarations, fields and body sorts. Admission requires matching the
   original entry, field names, offsets, storage types and extents.
   For example, the journal needs a local `i64` even though its arguments
   are pointers and its result is `i32`. The type of `FileChunk.pNext`
   refers back to `FileChunk` without expanding the record.
2. For typed inputs, `recover? f body layouts state objects` checks both
   `Fits` and `access`. The latter checks liveness, capacity, native address
   space, register provenance and access to the selected fields.
   `recover_iff` characterizes admission. `args_abi` identifies the erased
   arguments with the SysV register tuple.
3. For erased inputs, use [`fromVoid? f dialect state snapshot`](../../Silmaril/Machine/MachineIR/Typed/Packets.lean)
   with the **original** dialect and the [shared pointer descriptors and context](../../docs/projects/databases/sqlite-ssa-call-views.md).
   `bindings_abi` checks the order and pointee names of all parameters.
   `packet_spec` recovers a valid typed packet with exactly the given
   bits, metadata and provenance. Only the string argument permits null.
   Its comparison requires the local `i1` permission in the dialect.
   For a non-null string the shared descriptor additionally requires
   whole-object readability. A null packet must have no allocation.
4. Use the returned `Entry` with the theorems above. Admission does not
   check loaded code, the saved PC, mapped field bytes or the simple
   heap grants. Those remain separate machine premises.
   `length_ready` and `size_ready` derive the LLVM span, no-wrap and
   eight-byte alignment checks. `length_erase` and `size_erase` rewrite
   nominal memory evaluation to the shared scalar SSA observation for
   any heap or grants, including refused accesses.

The [profile erasure theorem](../../Silmaril/SSA/SimpleProfiles/Nominal/Thms.lean)
`viaVoid_eq` preserves the executable term through the void-pointer
projection, including its access metadata. `CallsABI.Nominal.void_call`
preserves a checked site's machine handler. `call_iff` identifies its
observation with the completed import monitor. A matching erased prototype
alone cannot establish the original pointee or the effects of a callee.

### Projections and aliasing

The journal's public signature takes `sqlite3_file *` and
`sqlite_int64 *`. The SSA memory body starts with a `MemJournal *`.
`Entry.journalArgs` supplies this view only after admission. `size_origins`
requires matching register provenance, compatible allocations and explicit
downcast authority. `journal_member` locates the `sqlite3_int64` field
at offset 24 in that allocation. `mutex_member` locates the embedded
`pthread_mutex_t` at offset zero. In each case, the two views of RDI
must describe one live block at the same offset.

Evidence for a dynamic type, allocation generation and permissions
must come from a trustworthy snapshot valid throughout the relevant
accesses. The checker cannot infer them from an address or certify
an arbitrary cast. Output may alias the input within one allocation.
Distinct live allocations must have disjoint ranges. The typed check
rejects the one-byte shifted output that the raw x86 profile accepts.
Source effective-type and alias rules still apply.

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
