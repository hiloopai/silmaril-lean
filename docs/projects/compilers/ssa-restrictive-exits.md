# Neel Krishnaswami’s λ_lab equations at restrictive exits

Neel Krishnaswami wrote *ssa-v2*, including λ_lab, its threaded refinement
calculus and the one-step lifting proofs. This extension uses revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [notices and third-party attribution](../../../NOTICES/KrishnaswamiSSA)
and [pinned development](../../../Silmaril/SSA/Krishnaswami).
The precondition construction, lifting proofs and examples here are new.
They leave the pinned rules and the [coverage ledger](ssa-v2/concurrent.md)
unchanged.

## Result for S8

One endpoint suffices in the cases below, even when the input and different
exits require different resources. The conclusion is a derivation in
`SSA.Ref.CDer`, for either value of the thread-law flag. Exits can depend on
the environment and the returned value, and may promise arbitrary effects.
The equation can pass through terms with actions absent from both endpoints.

The question comes from `notes/lab-assertions.md` §6.1,
`notes/lab-assertions-issues.md` issue 2 and
`notes/concurrent/theorems.md` §6.1. The input equation is
[`SSA.ConcurrentSyntax.BasicEq`](ssa-concurrent-syntax.md). This uses
**every** pinned `LEqv` rule except pure uniformity, including transitivity,
both substitution mechanisms via the λ_lab axioms, and loop unfolding,
naturality and diagonal. The [uniformity separation](ssa-conservativity.md#why-pure-uniformity-cannot-be-derived-in-general)
is a different obstruction.

Import [`Silmaril.SSA.RestrictiveExits.Thms`](../../../Silmaril/SSA/RestrictiveExits/Thms.lean).
The declarations are in `Silmaril.SSA.RestrictiveExits`.
`TypedOn` uses the pin’s rule-indexed `CDerOn` in either mode.
`SSA.Conservativity.Typed` uses the full `CDer` in partial mode.
Both existentially quantify the region effect and retain the specified
label refinement. The target `SSA.Conservativity.equation` uses the real
embedding `LTm.emb` at the original refinements.

| Theorem | Evidence needed for the first endpoint |
| --- | --- |
| `lift_without_inv` | A typing omitting just `roInv`. Both effect transfer rules are allowed. No condition on specifications. |
| `lift_graded` | A typing omitting `eqEffectReg` and `eqEffectLab`. Each symbol in the endpoint satisfies `RespectsRO`. |
| `lift_std` | A typing with `CRule.NoEqEffect` on the standard heap. `std_ro` checks the specifications and grades for all five symbols. |
| `lift_unchanged` | Full typing. Each symbol in the endpoint satisfies `Unchanged`. Includes arbitrary loops without actions or using just standard reads and scheduler choices. |
| `lift_pure` | Full typing and Krishnaswami’s `LTm.Pure` for that endpoint. |
| `lift` | `Admits` for some ghost sort. No typing premise. |

`Unchanged` requires every post-state to equal every pre-state for the same
argument and ghost, across all results. `RespectsRO` requires this only for
symbols with some invocation graded read-only. The symbol test uses
`ConcurrentSyntax.Within`. No theorem above needs `FreePre`, a common frame,
closure of the caller’s region axioms under substitution or typing of any
intermediate term. Swap endpoints using symmetry if the other side is easier
to type. The resulting equation may use the full rule set.

## How to obtain and use the precondition

[Definitions](../../../Silmaril/SSA/RestrictiveExits/Defs.lean) and
[contracts](../../../Silmaril/SSA/RestrictiveExits/Contracts.lean) define
`wp Sg B (u.emb T) γ Q`. It maps an exit family to an input family.
`Admits` is pointwise inclusion of the requested input in this family with
the requested exits. A jump selects just its actual exit. An action splits
off a pre-state and retains a residual frame. Every compatible post-state
must feed the continuation. For a fresh result we may exclude the support
of an existential value of sort `B`. A partial loop takes the greatest
fixed point of the monotone backwards map. There is no termination test.
Extra constructors of `CTm` have a permissive fallback used in induction.
The sufficiency and equality theorems apply to real λ_lab code only.

* `wp_equal` proves equality of the calculated families for every environment
  and every exit family. `admits_iff` specializes this to refinements.
* `without_inv`, `graded` and `unchanged` produce a ghost sort and admission
  from the respective typings. `reg_iff` characterizes full region typing
  exactly for state-preserving symbols.
* `type_reg` and `type_lab` derive partial typings. The former gives some
  effect, the latter clears the entry effect promises. Given the first
  partial typing and admission, `same_reg` and `same_lab` recover the
  **original** effect or label promises for the second term by inner equality.

The [proof modules](../../../Silmaril/Proofs/SSA/RestrictiveExits)
use the following parts of the pin.

| Construction | Source correspondence |
| --- | --- |
| `Transform`, `Semantic` | `lean/SSA/Lab/{Syntax,SubstLemmas,Fix}.lean` and `lean/SSA/Conc/Embed.lean`. Substitution composes the maps. Nested greatest fixed points satisfy diagonal. |
| `Equivariant`, `Represent`, `Structural` | `lean/SSA/Ref/Assn.lean` and `lean/SSA/Nom/Support.lean`. Permutation transport represents the sets by actual assertions. Products encode environments and sums combine finitely many support bounds. |
| `Action`, `Typing`, `Equation` | `lean/SSA/Conc/{Rules,MetaLaw,Embed}.lean`. A temporary product binder supplies the ghost and exclusions. Existential rules hide it. The proof first uses empty region axioms, then extends to arbitrary axioms. Closed effect bounds and value contexts follow the public Conservativity development. |
| `Guard`, `Endpoint`, `Lift`, `Standard` | `lean/SSA/Conc/{MetaRules,EffAlg}.lean`, `lean/SSA/Ref/RulesTotal.lean` and `lean/SSA/Std/{Specs,Eff}.lean`. A stronger postcondition tracks preservation of the initial state and the exit grade when needed. A decreasing variant supplies a partial loop invariant by existential closure. |

## Checked examples and limits

Import [`Clients`](../../../Silmaril/SSA/RestrictiveExits/Clients.lean).
The `Cell` namespace specializes to the standard machine on natural-number
names. `live` supplies a cell containing zero in every environment.

* `dispose_typed` types a free followed by a jump that requires the empty
  resource. `calculation` composes stoup and product β under the free.
  `dispose_eq` applies `lift_std`. `disposal` checks admission directly.
  `no_frame` excludes **every** common frame of `Conway.framed_reg`.
* `loose` changes just the read postcondition to admit all heaps.
  `loose_valid` checks every triple against the original machine.
  `peek_typed` uses `roInv` to preserve the cell at the exit.
  `peek_not_admitted` excludes **every** ghost sort. The specification permits
  returning the empty heap, so the residual frame would have to own the
  cell already consumed by the precondition. Heap disjointness forbids it.
  `peek_requires_inv` proves that any rule set deriving this typing must
  include `roInv`. `peek_beta` still derives a stoup β equation at that type.

Thus valid specifications and full endpoint typing do **not** imply
admission in general. This counterexample concerns the precondition method.
It does not refute unrestricted S8 without uniformity. Lifting from two
arbitrary full typings remains unresolved when neither endpoint meets any
criterion above. This includes the general standard-heap case combining
`roInv` with equality-based effects and state-changing actions. No
sequential-calculus lifting, transfer of totality, new uniformity rule or
operational completeness theorem is asserted.

## Reproduce

```sh
lake build --wfail +Silmaril.SSA.RestrictiveExits.Clients
make check CHECK_TARGETS='+Silmaril.SSA.RestrictiveExits.Thms +Silmaril.SSA.RestrictiveExits.Clients'
lake env leanchecker --fresh Silmaril.SSA.RestrictiveExits.Clients
```
