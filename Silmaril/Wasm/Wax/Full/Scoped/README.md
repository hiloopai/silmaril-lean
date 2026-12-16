# Scoped numeric WAX construction

This optional fragment builds [intrinsic Core](../../../Validation/Intrinsic/Defs.lean)
and independently embeds its input in the full WAX AST. No production pipeline imports it.

- [Numeric builders](../../../Validation/Intrinsic/Numeric/Defs.lean) freeze the type table,
  imports, definition slots and exports before checking bodies. A slot is a **type** index.
  Absolute function indices count imports first. Forward and recursive calls can therefore
  refer to a signature before its body exists. Compose parts under the same final header.
  Appending to an index space preserves references. Prepending requires a bounded shift.
- [Scoped terms](Defs.lean) index reads, writes and calls by the context and ordered numeric
  types. Parameters precede initialized locals. Core stacks grow on the right. Call arguments
  each produce one value. Calls may return several. An inline `if` has one result, with its
  label pushed in both branches. A multi-result block would require a type index.
- [Source erasure](Erase/Defs.lean) supplies explicit signatures and generated names.
  [Header evidence](../../../Validation/Intrinsic/Numeric/Thms.lean) reuses the existing
  declaration checks. The bodies are indexed terms. A proof attached to a raw module
  certifies a finished value but supplies no such constructors.

## What commutes

Write `A = m.erase`, `W = m.compile.erase` and
`N = Decompile.ExportOrder.withFieldOrderExports`. Core erasure preserves the given order.
[The square](Thms.lean) compares `RoundTrip.compileCore A` with `.ok W` for exact
agreement or `.ok (N W)` for explicit regrouping. The compiler output is left untouched.
Given the latter equation, the former holds exactly when `ExportsInFieldOrder W`.

[Export agreement](Exports/Thms.lean) holds for every scoped module with at most
2³² functions including imports. Concatenating the production attribute reader's
results at the absolute indices gives exactly `(N W).exports`. Export typing supplies
target coverage. The bound prevents repeated targets from index wraparound.
[Production grouping](../Decompile/ExportOrder/Thms.lean) preserves input order
within a target. Thus `z → 1, first → 0, a → 1` becomes `first → 0, z → 1, a → 1`.
Aliases are legal. Duplicate names are rejected. A permutation with unique names
preserves static lookup independently of the ordering policy.

This proves no equivalence for execution, host enumeration or bytes. The validity and
validator theorems use the original ordered interface of `W`. Targets outside the
decompiler's field list can be dropped by `N` on unrestricted Core modules.

## Proof boundary and checks

[The family adapter](Family/Thms.lean) reuses the ordered integer family theorem for
matching source and target projections. It supplies closed conditions and
[`Correspondence.Projects {}`](../Correspondence/Defs.lean), including validation and Core
projection. `compileCore` alone does not assert validation. [ScopedForward](Family/Tests.lean) proves agreement for independent integer
widths, a local write and a forward call in both export orders. Reversing the exports
breaks exact agreement. [The import/if comparison](Tests.lean) is an executable regression only.

The universal scoped squares are open propositions. Successful lowering and the function
bound form a candidate domain. Sufficiency for resolution and projection remains open.
Full untyped correctness is independent of this fragment.

A future explicit `wax%` target could emit `Header`, `Ready` and `Scoped.Module h` terms.
It would need to relate the original AST to erasure under an explicit naming, location and
defaulting policy and supply agreement with the validated pipeline. Unsupported syntax has
no unchecked constructor. No new quotation target or dispatch class is installed here.

```sh
lake --wfail build +Silmaril.Wasm.Wax.Full.Scoped.Tests +Silmaril.Wasm.Wax.Full.Scoped.Family.Tests
```
