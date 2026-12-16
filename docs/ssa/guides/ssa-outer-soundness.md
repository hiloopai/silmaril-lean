# Neel Krishnaswami’s concurrent SSA equations

**Neel Krishnaswami** wrote *ssa-v2*, including the calculus, semantics, original
proofs and notes. This extension uses the unchanged port at
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [attribution and source tree](../../../NOTICES/KrishnaswamiSSA/README.md).
All source paths below are relative to *ssa-v2*. The new results assemble the
typed pool laws, interpret both equation flags, prove a converse for sequential
denotations and separate the two flags by a derivable lock equation.

Import [`Silmaril.SSA.OuterSoundness.Thms`](../../../Silmaril/SSA/OuterSoundness/Thms.lean).
The declaration namespace is `SSA.OuterSoundness`.

## T2 holds for every pinned derivation

In `notes/concurrent/theorems.md` (T2), equality requires safety on both sides
and agreement of their pools. At the standard heap model, `standard` gives
this interpretation for every `Ref.CDer`, including derivations using
`eqEffectReg` and `eqEffectLab`. Use `standard h.toCDer` for `CDerOn`,
`equation` for `CEq`, `region` for the two validities and `PoolEqAt`,
and `label` for `CEqLab` at every incoming exit. The pool observations
include ends, covers, divergence and infinite runs. There is no depth bound.

| Source under `lean/SSA/` | Public result and hypotheses |
| --- | --- |
| `Conc/EqLaw.lean`, `Conc/EqPoolGoals.lean` (L2) | `sat_outer` proves Krishnaswami’s `EqSem.Sat … true` from inner satisfaction for pools, equivariance, no invention of names, W1, local actions and precise locks. `sat_standard` discharges these hypotheses. |
| `Conc/Rules.lean`, `Conc/Sound.lean` (T1, T2) | `mixed` uses `EqSem.ofTEq` for `false` and `EqSem.pool` for `true`. The two effect rules require an equation at `false`. `sound` then interprets both flags by pool equality using [unbounded P7](ssa-pool-bisim-counter.md). |
| `Std/EqPoolRoCut.lean`, `Std/EqTEqEff.lean` | `standard` instantiates `sound`. In addition to the machine and lock hypotheses above, the general theorem requires W2, valid action specifications and typed equality of the signature axioms on valid terms. These imply inner satisfaction for both relations with the standard segment predicates. |

The [law proof](../../../Silmaril/Proofs/SSA/OuterSoundness/Laws.lean)
adapts Krishnaswami’s assembly to all 15 outer constructors. It uses
the [four typed fork proofs](../../../Silmaril/SSA/ThreadLaws/README.md),
the pinned three lock laws, and Krishnaswami’s join and seven detach proofs
from `dc2923236a7349a66e9b3a9670d6590f23c112b5`, adapted in
`KrishnaswamiExtensions.Thread.PoolLawGoals`. Both terms must be valid.
The original locality and total typing premises of `forkFirst` and `forkPast`
remain. Precise locks justify commuting detach and release.

The raw `PoolThreadLaws.forkJoin` quantifies over trees where substitution
can reach a nested child’s return. `Silmaril.SSA.ThreadLaws.Nested.not_poolThreadLaws`
refutes that package. The typed `forkJoinAt` uses scoping proved for every
region denotation. Thus `sat_standard` gives an actual model of the pinned
**typed** laws without the false raw premise.

## T4 has two useful domains

* Inner equations admit the pinned effect rules even when the programs
  contain thread operations. Their typed equality keeps all three predicates.
* From semantic pool equality alone, `region_iff` and `label_iff` recover
  typed equality when **both** denotations are embedded model trees and every
  admissible heap can be tested with empty lock and thread tokens. The test
  can use a different obligation token. Labels require this for each exit.
  `AdmitsEmptyTokens.lift` covers ordinary heap assertions.
  `DeterministicRule.Sequential` and `SequentialLabel` permit ghosts and
  loops. `SequentialLabel.lam` lifts the region criterion through abstraction.

The [transfer proof](../../../Silmaril/Proofs/SSA/OuterSoundness/Transfer.lean)
uses Krishnaswami’s P9b (`Thread/PoolUnbridgeOrder.lean` at the same
`dc29232` revision) at the test part. It reconstructs typed equality at
the **original** part with its original postcondition and both safety proofs.
See also the [determinism rule](ssa-deterministic-rule.md).
`region_effects` and `label_effects` transfer the effect clause in either
direction. `effect_region` and `effect_label` give semantic validity from
standard derivations at either flag. The left typing supplies safety in the
requested partial or total mode. The right typing supplies effects.
For labels, erasing effects must make the entry types identical.
These are semantic conclusions. They add no inference rule to `CDer`.

## A typed counterexample

Krishnaswami’s later `lean/SSA/Conc/EqPoolNoEff.lean` at
`f28b28f2346deebf0906de388dd946181c52a194` uses tree counterexamples.
Here `roundTrip_eq` derives the outer equation between acquiring and
releasing a whole lock before returning unit, and simply returning unit.
`whole_nonempty` exhibits the input in each environment. The immediate
return has all three predicates. The initial acquire has none, even for
whole ownership (`roundTrip_no_effect`). This is a fact about the generator
table, independent of whether any particular execution waits.

`not_keepsEffAt` refutes transfer at **each** of `ro`, `det` and `nb` for
standard pool equality. `not_keepsEff` refutes the joint hypothesis.
`roundTrip_not_inner` rules out an inner derivation of the same equation
whenever the context has an environment. No claim of termination follows
from partial safety or `nb` alone. See [the concurrent safety API](ssa-csl-audit.md).

## Version boundary

T2 here quantifies over the pinned constructors. Later changes by
Krishnaswami include decision 43’s pure child premises and
`CDerOn.fork_pure` / `forkTotal_pure` in `lean/SSA/Conc/MetaDerived.lean`
at `711cf0cab4de013945e8ec850db0aa752b2a2165`, and
`CEqLab.fixUnif_pool` under purity and `KeepsNames` in
`lean/SSA/Thread/PoolUnifEq.lean` at `8d5fdbb09a099ed47c9c1ea9c8b8d451248764c4`.
The theorem does not quantify over those revisions or establish unrestricted
uniformity, completeness or full abstraction. No later `PoolFreshSim`
imports are needed. At `98dd29c346f437db05ab9000fb7c28055bf69a54`,
`Thread/PoolBridge.lean` and `Thread/PoolFreshSim.lean` use
`Known.supp_whole` for heap support and support of the entire part,
respectively. The pinned declaration is unchanged.

## Verification

Run from the repository root with the locked dependencies.

```sh
make check CHECK_TARGETS=+Silmaril.SSA.OuterSoundness.Thms
lake env leanchecker --fresh Silmaril.SSA.OuterSoundness.Thms
```

The following client checks the public import. For the transitive axiom
audit, use the [SSA audit](../../../tests/ssa/csl-audit/Audit.lean)
with `CSLAudit` replaced by `OuterSoundness` and `topics` limited to
`Silmaril.SSA.OuterSoundness` and `Silmaril.Proofs.SSA.OuterSoundness`.

```lean
module
import Silmaril.SSA.OuterSoundness.Thms

open SSA SSA.Nom SSA.Ref SSA.Std SSA.OuterSoundness
open SSA.DeterministicRule (unitExit exhaleEmp Sequential exhale_choice)
open scoped SSA.ProdAlg

example : (poolEq ℤ).Sat (effSem ℤ) (eff ℤ) (ax ℤ) true := sat_standard
example : ¬ (poolEq ℤ).KeepsEff (effSem ℤ) := not_keepsEff

variable {Γ : Ctx sig} (v : Tm sig .pure Γ (.base .lck)) (R : FmlIn (thr ℤ) Γ)

example : PoolEqAt (roundTrip v) (CTm.retUnit (thr ℤ) Γ) (whole v R) :=
  (region (roundTrip_eq v R)).2.2

example (P : Assn (model ℤ) Γ) :
    CEffReg (effSem ℤ) (unitExit (thr ℤ) Γ)
      (CTm.choice (exhaleEmp (thr ℤ) Γ) (CTm.retUnit (thr ℤ) Γ)) (liftA (thr ℤ) P) Fx.one := by
  have d := (exhale_choice (liftA (thr ℤ) P)).thr
  have hr : CDer (specs ℤ) (eff ℤ) (ax ℤ)
      (.reg .part (unitExit (thr ℤ) Γ) (CTm.retUnit (thr ℤ) Γ) (liftA (thr ℤ) P) Fx.one) :=
    .conseq .part (.app .part (.stoup .part) .unit (Fx.le_refl _)) (fun _ _ _ => trivial)
  exact (region_effects equivariant noInvent Heap.w1 localAct (locksPrecise_of_precise thr_precise)
    (Sequential.choice Sequential.exhaleEmp Sequential.retUnit) Sequential.retUnit
    (AdmitsEmptyTokens.lift P) (standard d) Fx.one).mpr (standard hr).2

example (P : Assn (model ℤ) (.unit :: Γ)) :
    CEqLab (teqEq ℤ) (unitExit (thr ℤ) Γ)
      (.lam (CTm.choice (exhaleEmp (thr ℤ) _) (CTm.retUnit (thr ℤ) _)))
      (.lam (CTm.retUnit (thr ℤ) _)) (.arr .unit (liftA (thr ℤ) P) Fx.one) := by
  apply (label_iff equivariant noInvent Heap.w1 localAct (locksPrecise_of_precise thr_precise)
    (SequentialLabel.lam (Sequential.choice Sequential.exhaleEmp Sequential.retUnit))
    (SequentialLabel.lam Sequential.retUnit) (fun γ e => AdmitsEmptyTokens.lift P (γ, e))).mp
  exact label (.congLam Fx.one (exhale_choice (liftA (thr ℤ) P)).thr)
```
