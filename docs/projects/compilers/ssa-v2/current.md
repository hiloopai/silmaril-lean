# SSA-v2 · current coverage

[Neel Krishnaswami](../../../../NOTICES/KrishnaswamiSSA/README.md)
wrote *ssa-v2*. The reference stays at
`80df7eaef18731316a51ccf036a32b6eb662b033`.
For the earlier λSSA see [Jad Ghalayini and Neel Krishnaswami](papers.md).
This page tracks new Silmaril comparisons against that fixed text.
It takes precedence over the [dated questions](README.md#outstanding-comparisons)
where the two differ. The [source indices](README.md#find-a-result)
and [kernel replay totals](checks.md) retain their original cutoffs.

## Changes since the historical matrix

Public main through [`7647858`](https://github.com/hiloopai/silmaril-lean/commit/76478582d460ae530ea153089793940250acb631),
16 December 2026. The starting point is the **evidence cutoff**
`bb9e1c6` in [#12621](https://github.com/hiloopai/silmaril-lean/pull/12621).
Some results below merged before that guide itself.

| Claim and public proof | Decision | Boundary |
| --- | --- | --- |
| [Base S2, S7 · #12626](comparisons/base-total-exits.md) | **Proved on embedded λ_lab.** `producer` recovers a stronger fresh exit even when the private name escapes. Contextual stoup β in either direction preserves mode, contract, grade and the equation, even with total loops and active read-only invariance. | The producer certificate uses a total typing at the one-name exit. Ghost terms have [counterexamples](comparisons/base-invariant.md). |
| [Base §4.9, M9 · #12632](comparisons/resources.md#m9-and-the-rule-for-loops) | **Negative for uniform derivability.** Even the local removal equation, valid in the token model, is underivable with either the bare table or the extra valid round premise. Registering refill derives removal and the loop conclusion. | [#12623](comparisons/reset-separation.md) needs the added premise for the loop separation. Semantic M9 [holds](comparisons/reset-reflection.md) with precision, the round premise and either endpoint typing. |
| [Concurrent §4.8, L1 · #12628, #12634](comparisons/havoc-derivations.md) | **Restricted derivations at both flags.** `response_iff` reduces all frames and typed suffixes to one unframed return. Unknown reads, unchanged writes and empty resets are covered. A reset owning one named cell absorbs across any independent primitive and exchanges with allocation. | Absorption retains a second reset. Free can fail exchange even on two cells. `cell_commute_of_ignores` needs an equation on the suffix. Semantic validity and adding a schema each differ from derivability in the pinned table. |
| [P4/T3, uniform representation · #12637](comparisons/contexts.md#uniform-representation-fails-in-the-parametric-calculus) | **False even for closed outcomes.** In a parametric model, one frame and three syntactic substitutions suffice. No single safe non-stopping program with holes preserves even the possibility of a return across all three. | This leaves the standard heap by itself separate. The soundness implication for derivable equations stands. The [P6 converse](concurrent.md#adequacy) has its own refutation. |
| [Parallel §§8.7–8, 9.4 · #12629, #12636](../../../../Silmaril/SSA/RALockTranslation/README.md#agreement-for-whole-threads) | **Restricted agreement.** `plain_implies_tracked` transfers an admissible triple forward for all initial known sets. `covered_iff` also reflects it with determinate gives and either no allocation or bounded hidden names at takes. `covered_plan` transports a registered plan. | Postconditions forget the final known set. [Completed handoff](../../../../Silmaril/SSA/RALockTranslation/README.md#what-crosses-a-release) transfers the same guarded heap and latest value. It requires the reserved view and a valid split. A triple alone supplies neither delivery nor progress. |
| [RA and Dvir–Kammar–Lahav traces · #12631](comparisons/ra-release.md) | **Strict implication.** Exact framed refinement implies concrete and abstract trace inclusion for branching acquire reads followed by a reply-dependent finite list of release writes. Both converses fail, even hiding the final reader. | `one_packing_iff` quantifies over all admissible snapshots and starting views. A single compact clock packing at one state can miss a write. |
| [Model classes · #12633](../ssa-unconditional-consequence.md) | **Premise-free validity differs over Set.** Removing a repeated scan is valid in every strong Elgot monad on Set. An indexed Elgot Freyd model on Set separates the open terms. Their only impure construct is iteration. | Finite input restores this rewrite. The [ideal model transfer · #12624](../ssa-principal-consequence.md) concerns a different background. Neither result identifies all model classes. |
| [Sail and source CSL · #12630](../../../../Silmaril/Machine/MemInterface/V2/Sail/RangeOwnership/README.md) | **Proved for split ranges.** An unlocked two-byte program has both source typings, exclusive claims and race freedom under both policies. Either write order reaches ordered readback after join when the addresses fit. | The source proof generates permissions for a certified fragment. A general mixed request handler need not have this certificate. |
| [Sail mixed accesses · #12627](../../../../Silmaril/Machine/MemInterface/V2/Sail/FutexDRF/Limits/README.md) | **Negative outside the protection premises.** Aliasing a lock word can separate weak and SC results. An initially absent byte needs an earlier plain store before a successful access. | Actual prefixes can agree while an infeasible success offer causes full conflict UB. Raw handler errors, issue-time faults and failed comparisons have different tests. |

## EEC† duality and purity

Krishnaswami's [purity remark](../../../../Silmaril/SSA/Krishnaswami/EEC/DualEqv/Defs.lean)
concerns the test on **syntax**. `Cmp.isPure_dc` preserves the test.
Here is the missing reverse-direction counterexample as a
[public theorem](../../../../Silmaril/SSA/CalculiTranslations/Purity.lean).
Apply a linear identity to an abort. Linear application fails the test.
Dualizing substitutes into the abort, which drops the application.
The value context contains the empty type. This gives no separating
runtime input and leaves [equational involution](comparisons/translations.md)
intact.

```lean
module
import Silmaril.SSA.CalculiTranslations.Thms

open SSA.EEC

example (S : SSA.Sig) (P : CTy S.Base) :
    ∃ t : Cmp S [.zero] (some P) P, t.isPure = false ∧ t.dc.isPure = true :=
  SSA.CalculiTranslations.dual_does_not_reflect_purity S P
```
