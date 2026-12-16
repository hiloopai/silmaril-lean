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
