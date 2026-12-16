# SQLite call sites in Neel Krishnaswami’s SSA

**Neel Krishnaswami** wrote *ssa-v2*. The source for `SSA.Sig`, `SSA.Ty` and
`SSA.Tm` is `lean/SSA/Iter/Syntax.lean` at revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[attribution and permission notice](../../../NOTICES/KrishnaswamiSSA/README.md)
and the [syntax header](../../../Silmaril/SSA/Krishnaswami/Iter/Syntax/Thms.lean).
The call dialect, partial interpreter, SQLite examples and proofs here are new
Silmaril work. They make no corrections to Krishnaswami’s development.

## Interface

Use the namespace `Silmaril.SSA.SQLite.CallsABI`.

| Header | Use |
| --- | --- |
| [Defs](../../../Silmaril/SSA/SQLite/CallsABI/Defs.lean) | Share one `Sig`, `Decl`, per-body `Env` and `Model W E` across front ends. |
| [Composition](../../../Silmaril/SSA/SQLite/CallsABI/Composition.lean) | Use `iterSig env` for a λ_iter signature and `Site.app` to construct an effectful instruction. |
| [Fragment](../../../Silmaril/SSA/SQLite/CallsABI/Fragment.lean) | `lower?` interprets variables, unit, pairs, lets and applications of those symbols. Other constructors return `none`. |
| [Thms](../../../Silmaril/SSA/SQLite/CallsABI/Thms.lean) | Admission, inlining, composition and wrapper proofs. |
| [Tests](../../../Silmaril/SSA/SQLite/CallsABI/Tests.lean) | Rejected declarations, successful and blocked inputs, counterexample to erasing an effectful call. |

Construct a declaration from the **observed** target, ABI and prototype.
`check? env d` returns a `Site env` only for a supported, unique match.
`check_spec` identifies the exact declaration returned. `admits_unique`
excludes conflicting signatures. Named local and foreign targets are
distinct. Indirect targets are individual nonzero addresses. This check
does not install a binding, evaluate a function pointer, or prove a
syscall exists. An empty environment admits no calls.

Arguments use an ordered product ending in unit, for example
`(p, n, ())` for `[.ptr, .i32]`. The signless integer widths are
8, 16, 32 and 64 bits. Pointer addresses use 64 bits and have a separate
sort. Void results use unit. Only fixed signatures with at most six
register arguments are supported. Linux calls require a native number
below the x32 tag and a raw 64-bit result.

## Observation and rewrite obligations

`Contract.run` requires the precondition **and** the postcondition for
each finite return. Callers must establish defined C expressions, live
objects, field layout, aliasing and permissions, and exclude LLVM poison
and undef where a defined argument or return is required. Those facts
cannot be recovered from register bits. Include external state in `W`
and all observable events in `E`. No local, indirect, foreign or
syscall handler is implicitly pure. A client can use `Event` to retain
the target, prototype, arguments and reply.

- `lower_let_inline` rewrites the denotation of an actual typed let
  given successful lowering of both subterms and an exact handler
  summary. Argument evaluation happens first. Rejection contributes no
  return. The summary trace precedes the continuation trace.
- `refine_bind` lifts one-way inclusion on an input and supplies a
  composed return witness. It requires an actual candidate return and a
  continuation with a return for every reference outcome.
- `frames_bind` proves final-state preservation outside the union of
  the two write footprints. Transient, volatile and concurrent accesses
  require a richer observation. A final-state frame does not justify
  reordering potentially aliased accesses.

These rules compare finite returning executions. Equality on an empty
domain gives no definedness or progress result. Divergence, exceptions
and concurrent scheduling are outside this fragment.

## Worked call

The default SQLite 3.54.1 [amalgamation](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L31244)
implements `pthreadMutexEnter` by calling `pthread_mutex_lock` on the
first field of the mutex and ignoring its integer status.
The [build receipt](../../../corpus/elf/sqlite/x86_64/receipt.json) selects
the pthread implementation without debug or homegrown recursive mutexes.
`lower_enter` reduces `enterTerm` to `pthreadMutexEnter`. `enter_iff`
identifies its exact trace and state for **any** returning lock contract.
Non-nullness, a live and initialized mutex, correct recursive use and
field address equality are obligations of the source and provider.
`Tests.cannot_erase` exhibits a handler for which deleting the call
changes both the trace and the final state. It makes no claim about
pthread implementation behavior.

## Check

```sh
lake build --wfail +Silmaril.SSA.SQLite.CallsABI.Tests
lake env leanchecker --fresh Silmaril.SSA.SQLite.CallsABI.Tests
```

## Nominal bodies

[Nominal.Defs](../../../Silmaril/SSA/SQLite/CallsABI/Nominal/Defs.lean)
adds an optional source interface in `Silmaril.SSA.SQLite.CallsABI.Nominal`.
Set `Body.types` to the permitted base sorts, `self` to the declaration
being implemented and `calls` to its permitted callees. `Body.WF`
checks the whole table, including recursive prototypes and target
uniqueness after erasure. `Site.app` consumes the **nominal** operand
type. Use canonical names such as `.ptr "sqlite3_str"`,
`.ptr "MemJournal"`, `.ptr "sqlite3_mutex"` and
`.ptr "pthread_mutex_t"`. A function pointer uses `.fnptr` with
a prototype name. The client must associate that name with a signature
and justify dispatch to the observed address. There are no implicit
pointer casts.

`Ty.erase` describes storage. Both pointer kinds use 64 address bits.
Body-only `.f32` and `.f64` use their bit patterns. `Ty.toABI?`
rejects floats in call signatures. `Val t` retains its nominal sort
even when two sorts have the same bit representation. `check_erased`
proves the forward direction of admission only.
`Examples.erasure_does_not_reflect` shows that checking the erased
declaration alone accepts the wrong pointee.

[Body.Term](../../../Silmaril/SSA/SQLite/CallsABI/Nominal/Syntax.lean)
uses Krishnaswami's intrinsically typed terms with one input tuple and
the declared result. All base sorts belong to the body.
[Body.eraseTerm](../../../Silmaril/SSA/SQLite/CallsABI/Nominal/Erase.lean)
preserves the effect index, binder positions and erased interface for
the full syntax. `erase_bind` identifies the complete finite-return
relation of a call under a continuation. The interpreter still covers
only its documented subset. No semantic claim for loops or floating
point operations follows from structural erasure.

### Object identity and recursive layouts

[Layout](../../../Silmaril/SSA/SQLite/CallsABI/Nominal/Layout.lean)
checks ordinary LP64 record descriptions. An embedded record must occur
later in the layout table. A pointer to a record needs only its nominal
sort, allowing recursive pointers and opaque types. `layoutsOK` rejects
by-value cycles, duplicate names, overlapping or out-of-order fields,
invalid extents and misaligned offsets. Empty field lists permit opaque
storage. Unions, bit fields, packed records and arrays have no field
semantics here.

`Location Id` tracks an allocation identity and an offset independently
of the pointer bits. Given a live block table and a valid root location,
`layout_member` and `member_within` justify projection to a fitting
member with the same identity, correct alignment and a nonwrapping
address. The block table, type of the root, accurate layouts, C effective
type, disjointness where required and read/write permissions are external.
`Location.pointer` alone proves none of these.

The [examples](../../../Silmaril/SSA/SQLite/CallsABI/Nominal/Examples.lean)
use the amalgamation at lines 31022, 109828 and 109857. GCC 14.2.0-19
with the receipt flags checks these sizes, alignments and offsets via
`sizeof`, `_Alignof` and `offsetof`. The Lean proofs check the supplied
layouts and the call rewrite. They do not parse the C declarations.

| Record | Size | Alignment | Member and offset |
| --- | ---: | ---: | --- |
| sqlite3_mutex | 40 | 8 | embedded pthread_mutex_t at 0 |
| pthread_mutex_t | 40 | 8 | opaque |
| FileChunk | 16 | 8 | pNext points to FileChunk at offset 0 |
| MemJournal | 80 | 8 | pFirst points to FileChunk at offset 16 |

`Examples.first_field` proves the equality of addresses and validity
of the embedded view. `Examples.first_field_call` rewrites the call on
that view to `pthreadMutexEnter` at the original address.
`Examples.erased_term` checks the λ_iter call after address calculation.
These are selected members only.

```sh
lake build --wfail +Silmaril.SSA.SQLite.CallsABI.Nominal.Examples
lake env leanchecker --fresh Silmaril.SSA.SQLite.CallsABI.Nominal.Examples
```
