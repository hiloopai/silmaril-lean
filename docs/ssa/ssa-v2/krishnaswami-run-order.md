# Neel Krishnaswami’s standard pool equations on runs

**Neel Krishnaswami** wrote *ssa-v2* and its Lean proofs. Silmaril publishes
the [revised calculus](../../../Silmaril/SSA/KrishnaswamiRunOrder/Thms.lean)
with his permission at `aec6fb553e800aebde68380dab7b86ef6da49fba`.
See the [notice and third-party credits](../../../NOTICES/KrishnaswamiSSA/README.md)
for the original `80df7eaef18731316a51ccf036a32b6eb662b033` pin.
Silmaril added the compatibility theorems below and the
[worked client](../../../tests/ssa/krishnaswami/RunOrder.lean).

**The standard model now observes possible stuckness.** The switch proposed in
`notes/concurrent/refinement.md` §4.14 at `a441ece4` is implemented in
`34bc3cf`. The law exchanging two acquisitions leaves the table. The other
fourteen thread and lock laws hold on runs. For the first time this supplies
outer law satisfaction for the standard run equality.

The next release proves [erasure on the atomic stage](krishnaswami-atomic-erasure.md)
using this calculus. For the later partial read-only rule and the two
orders on pools, see the [standard SC API at 2cf150ea](krishnaswami-lift-std.md).

## Which names to use

| Meaning | Earlier release | This release |
| --- | --- | --- |
| Standard four-clause equality | `SSA.Designated.SC.Std.poolEq` | Same name |
| Standard run equality | `SSA.Designated.SC.Std.poolEqR` | `SSA.RunOrder.SC.Std.poolEq`, definitionally equal |
| Law table | `SSA.Designated.Ref.CLaw` | `SSA.RunOrder.Ref.CLaw` |
| Satisfaction for a given equality `E` | `E.Sat Es 𝓔 Ax b` | `E.SatRun Es 𝓔 Ax b` |
| Derivations and typed contexts | `SSA.Lockset.Ref.CDer`, `CDerOn`, `CCtxDer` | Same suffixes in `SSA.RunOrder.Ref` |

Terms, judgments, rule names and the general `EqSem.pool` and `EqSem.poolR`
are shared. **`SatRun` selects the revised law table**, independently of which
equality `E` tests. Importing this release never changes `Sat`.

```lean
module
import Silmaril.SSA.KrishnaswamiRunOrder.Compatibility.Standard.Thms

open SSA.RunOrder.SC.Std
open SSA.Designated.SC.Std (eff effSem ax)

example : (poolEq ℕ).SatRun (effSem ℕ) (eff ℕ) (ax ℕ) true ∧
    ¬ (poolEq ℕ).Sat (effSem ℕ) (eff ℕ) (ax ℕ) true :=
  TwoLocks.separates
```

## What follows from the switch?

In the table, `Ref` and `SC.Std` are relative to `SSA.RunOrder`. The source
paths are under `lean/SSA/`. The [earlier comparison](krishnaswami-pool-laws-r.md)
gives witnesses for both strict inclusions between equality at a type, on runs
and under the four tests.

| Source and question | Checked answer and premises |
| --- | --- |
| §4.14(a), [SC/Std/LePool](../../../Silmaril/SSA/KrishnaswamiRunOrder/Std/LePool/Thms.lean) | `ceqReg_poolEq_le_iff` identifies the choice equation with validity of both sides and `PoolLeAtR`. `ceqReg_poolEq_iff_le` gives equality by mutual refinement. The shorter `poolEqAt_std` and `poolLeAt_std` conclusions still forget stuckness. |
| §4.14(b), [SC/Std/UnitPred](../../../Silmaril/SSA/KrishnaswamiRunOrder/Std/UnitPred/Thms.lean) | The general acquisition inequality and its choice equation retain the four tests. `ceqReg_acquire_release_le_std` is historical. `n1_le` spells out `EqSem.pool`. At a half share, [`n1_not_leR`](../../../Silmaril/SSA/KrishnaswamiRunOrder/Std/Stuck/Thms.lean) refutes the inequality on runs. The two unit statements survive. The whole-lock witness still refutes [preservation of the full effect clause](../../../Silmaril/SSA/KrishnaswamiRunOrder/Std/EqPoolNoEff/Thms.lean) for each predicate. |
| [SC/Conc/EqPoolRLaw](../../../Silmaril/SSA/KrishnaswamiRunOrder/Conc/EqPoolRLaw/Thms.lean) | `Ref.sat_ofPoolR` proves outer satisfaction from W1, equivariance, no invention, locality, (I0), valid-endpoint run equality for axioms and `PoolThreadLawsR`. (I0) excludes `some ∅` as the response to a model action. `poolEqAtR_ofLaws` needs only the inner laws and the thread laws. No swap exclusion remains. |
| [SC/Std/EqPoolThr](../../../Silmaril/SSA/KrishnaswamiRunOrder/Std/EqPoolThr/Thms.lean) | `sat_poolEq_proved` needs only an infinite name type with decidable equality. `CEq.sound_std` handles regions and labels. `CEq.poolEqAtR_std`, `CEq.ctxEqR_std` and `CLe.poolLeAtR_std` give the stronger observations. `CEq.out_ctx_std` gives equal ordinary outputs and fault freedom after typed substitution. |
| §4.14(c), [RA/Adequacy](../../../Silmaril/SSA/KrishnaswamiRunOrder/RA/Adequacy/Thms.lean) | Given an RA overlay, (I0) and axioms sound at a type on valid endpoints, `Ref.sat_eqPoolR_ra` proves satisfaction on the **underlying SC machine**. `Ref.CDerOn.ctxEq_thr_raR` also requires valid specifications, `ActValid`, nonempty formulas and the two rule conditions below. It concludes ordinary RA contextual equality. The `_of_sat` form accepts conditional law satisfaction in place of (I0). |

**The rule conditions matter.** Outer `det` requires `DetSound` and outer
`fixUnif` requires `Unif` when enabled. Neither applies to the inner flag or
to uniformity for names. The client uses the revised heap derivation of
allocate/read/free returning 7, obtains run equality and ordinary RA
contextual equality, and transports the derivation back. See the separate
work on [determinacy](comparisons/outer-equations.md) and
[unrestricted uniformity](comparisons/outer-uniformity.md).

Under §4.14(e), endpoint and context validity retain stage 1 safety.
This switch proves neither RA `out⁺` nor replacement of safety by validity
on runs. Read-only invariance, unit predicates defined by refinement and
the proposed B7 renaming are separate work.

## Reusing earlier proofs

Silmaril’s [derivation adapters](../../../Silmaril/SSA/KrishnaswamiRunOrder/Compatibility/Derivations/Thms.lean)
preserve the parameters and rule set. Use `CDerOn.toHistorical` or
`CDer.toHistorical` in the forward direction. `CDerOn.ofHistorical`
suffices in reverse if `¬ R true .law`, with no restriction on inner laws.

The [satisfaction comparison](../../../Silmaril/SSA/KrishnaswamiRunOrder/Compatibility/Satisfaction/Thms.lean)
proves `satRun_inner_iff` for any equality. For run equality,
`historical_sat_poolR_iff` says exactly when the historical outer table
holds. Both the revised table and `ValidSwaps` must hold. This equivalence
uses only the parameters defining the equality. It needs no (I0) or
separate assumption of inner or thread laws.

For the [two-lock witness](../../../Silmaril/SSA/KrishnaswamiRunOrder/Compatibility/Standard/Thms.lean),
`TwoLocks.not_law` rules out **every** revised law with valid premises for
the swap. `TwoLocks.not_derivable` rules out a derivation under the two
conditional rule premises above. The [historical witness](krishnaswami-pool-laws-r.md)
and both historical endpoint validities remain available.

## Provenance and checks

The [file delta](delta-run-order.tsv) covers six commits after the
[interpretation release](krishnaswami-interp-erasure.md). It maps new header
locations even where the source text stayed identical. Three standard
modules disappeared upstream. Their public imports and all 21 retired
source names remain in historical releases. For current names, apply the
longest matching [prefix](run-order-names.tsv) before the earlier tables.

The comparison covered all 800 source imports, 20,403 public types
(12,567 explicit theorems) and 3,029 non-proof values. Six names are new,
1,171 have revised targets and 19,226 retain their targets. The comparison
checks types and definition values modulo renaming and definitional equality.
It does not compare proof terms. The audit counts earlier versions and
private proof dependencies and permits only `propext`, `Classical.choice`
and `Quot.sound`.

```sh
make check CHECK_TARGETS='+Silmaril.SSA.KrishnaswamiRunOrder.Thms'
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiRunOrder.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/RunOrder.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 809 \
  KrishnaswamiRunOrder KrishnaswamiInterpErasure KrishnaswamiPoolLawsR KrishnaswamiPoolContexts KrishnaswamiRunTriples KrishnaswamiStageSound KrishnaswamiStageClauses KrishnaswamiStageOps \
  KrishnaswamiOpSpecs KrishnaswamiErasure KrishnaswamiDesignations KrishnaswamiRunSafety \
  KrishnaswamiGuarded KrishnaswamiSyntax KrishnaswamiPoolLaws KrishnaswamiRuns \
  KrishnaswamiValidity KrishnaswamiBridge KrishnaswamiMessage KrishnaswamiCASUse \
  KrishnaswamiProtocols KrishnaswamiCAS KrishnaswamiAtomic KrishnaswamiMarked \
  Krishnaswami599 Krishnaswami9BA KrishnaswamiB387 KrishnaswamiDec16 \
  KrishnaswamiRevised KrishnaswamiExtensions Krishnaswami
```
