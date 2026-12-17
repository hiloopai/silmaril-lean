# The determinacy rule for equality of SC pools

**The revised choice rule holds on the standard heap.** If adding a
branch to a total deterministic region does not change its behavior,
the two regions are equal under the hypotheses of the rule. Use
[`SSA.V4b3f8f5b.SC.Std.detSoundOrder`][std].

**Neel Krishnaswami** proves the choice rule conditional on the
tree converse (C) in *ssa-v2*, `notes/concurrent/invariant-safety.md`
§7.13, revision `990f4482dfe327f5a27021e26ae4f34469b577f9`.
Silmaril supplies [the standard proof of (C)](krishnaswami-det-conv.md)
and applies it to his theorem (17 December 2026).

## From absorption to equality

Let the branches be `r` and `d`. The argument applies at each supported input.

1. Run validity and comparison of the first segments give
   `r ≤ r ⊕ d`. Absorption supplies `r ⊕ d ≤ d`.
2. The effect of `d` gives [inductive determinacy](krishnaswami-det-runs-thread.md).
   Its total-mode triple rules out autonomous divergence from the initial pool.
3. (C) gives `d ≤ r`. Both run triples and both comparisons constitute
   equality of pools on runs.

The proposition `EqSemRuns.DetSoundOrder` includes nonblocking tags
on both branches and the effect promise of the left branch.
[Krishnaswami’s proof][proof] does not use those three premises.
The public statement preserves them. The historical
[single-witness choice rule](deterministic-choice.md) concerns the
earlier effect predicates.

## Choosing an import

All names in this table are relative to `SSA.V4b3f8f5b.SC`.
The terms, derivations and pool equality are shared across revisions.
Use the explicit revised names `EqSemRuns.DetSoundOrder E`,
`EqSemRuns.SatOrder E` and `SSA.V4b3f8f5b.Ref.CJudg.SemOrder`.
Field notation on a shared object can select a historical statement.

| Name | Premises |
| --- | --- |
| [`EqSemRuns.pool_detSoundOrder`][conc] | Machine equivariance, no invention of names, W1, action locality, (I0) and `Pool.DetConv` at the thread model. |
| [`Std.detSoundOrder_std`][std] | Krishnaswami’s standard choice rule assuming (C). |
| `Std.detSoundOrder` | Silmaril’s application of the preceding rule to `Pool.DetConv.standard`. No additional premise. |
| `Std.CDerOn.soundOrder_std_ofConv` | Krishnaswami’s standard soundness theorem assuming (C), satisfaction of enabled laws, full uniformity when `fixUnif` is enabled, and total-mode read-only invariance when `roInv` is enabled. |

The [client][client] proves a choice equation and uses the soundness
theorem with `det` allowed at either flag. These results do not assume
a general proof of (C) for arbitrary machines.

The [standard soundness supplement](krishnaswami-sound-order-converse.md)
uses the proved laws and (C). It distinguishes the two remaining
guards in Krishnaswami’s induction from the all-rules result
for derived judgments.

## Reproduce the checks

```lean
module
import Silmaril.SSA.KrishnaswamiClosedRuns.Std.DetOrder.Thms

open SSA.Designated.SC.Std
example (A : Type) [DecidableEq A] [Infinite A] :
    SSA.V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (poolEqRuns A) :=
  SSA.V4b3f8f5b.SC.Std.detSoundOrder
```

```sh
m=Silmaril.SSA.KrishnaswamiClosedRuns.Std.DetOrder.Thms
make check CHECK_TARGETS="+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/DetOrder.lean
lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/ssa/krishnaswami/DetConvAudit.lean Conc.DetOrder Std.DetOrder
lake env leanchecker --fresh "$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

See the [author notice][notice], [source paths and SHA-256 hashes](delta-det-order.tsv)
and [source names](det-order-names.tsv). The tables include (C) and
the three conditional theorems from the two new `DetOrder` files.

[conc]: ../../../Silmaril/SSA/KrishnaswamiClosedRuns/Conc/DetOrder/Thms.lean
[std]: ../../../Silmaril/SSA/KrishnaswamiClosedRuns/Std/DetOrder/Thms.lean
[proof]: ../../../Silmaril/Proofs/SSA/KrishnaswamiClosedRuns/Conc/DetOrder.lean
[client]: ../../../tests/ssa/krishnaswami/DetOrder.lean
[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md#effects-on-sc-runs
