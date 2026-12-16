# Neel Krishnaswami’s safety and refinement on runs

**Neel Krishnaswami** wrote *ssa-v2* and these proofs. Silmaril publishes
them with his permission. This cut is
`1df3cb17934d33043540b19d20eeca6dc938c1b3`.
The [notice](../../../NOTICES/KrishnaswamiSSA/README.md) records the
original pin `80df7eaef18731316a51ccf036a32b6eb662b033` and third-party
credits. The client and comparison are Silmaril additions.
All [Guarded](krishnaswami-guarded.md) types and proofs are retained.
For the same judgments indexed by choice, location, thread and lock names,
see [signature designations](krishnaswami-designations.md).

## Can a typing be interpreted directly on runs?

Yes, under the hypotheses of K3. The
[client](../../../tests/ssa/krishnaswami/RunSafety.lean) applies both
`CDerOn.valid` and `CDerOn.reg_validRuns` to the same partial derivation.
It proves both conclusions without identifying the two notions of safety.

- [J7–9 and K1](../../../Silmaril/SSA/KrishnaswamiRunSafety/Thread/PoolValidNode/Thms.lean)
  give rules for unfolding and for actions, observation and thread nodes.
  [Names](../../../Silmaril/SSA/KrishnaswamiRunSafety/Thread/PoolValidNames/Thms.lean)
  and [K2](../../../Silmaril/SSA/KrishnaswamiRunSafety/Conc/LawsRuns/Thms.lean)
  supply the frame and name laws for the interface.
- [K3](../../../Silmaril/SSA/KrishnaswamiRunSafety/Conc/SafetyRuns/Thms.lean)
  constructs `SSA.Guarded.Ref.scRunsSafety`. The partial relation is
  `scRuns`. The total relation remains `scSafetyTot`. Its forgetful
  implication passes through partial tree safety to validity on runs.
  `scRuns_sub_leRet` gives substitution along the order with the stuck clause.
- [Soundness](../../../Silmaril/SSA/KrishnaswamiRunSafety/Conc/SoundRuns/Thms.lean)
  requires machine equivariance, no invention, W1, local actions, valid
  specifications including freshness and the effect generator laws.
  `CDerOn.reg_validRuns` and `lab_validRuns` work for either typing mode.
  Disable `roInv` at **both** flags and both `eqEffect` rules at
  `false`. `soundRuns` instead accepts rule-specific evidence, including
  read-only invariance of `scRuns` and transfer to SC when required.
  It does not prove those extra premises for every rule set.

The [segment proof of read-only invariance](run-invariance.md) closes
the `roInv` premise in a separate Silmaril extension.

## Which order includes deadlock?

[R0](../../../Silmaril/SSA/KrishnaswamiRunSafety/Thread/PoolLeR/Defs.lean)
defines `SSA.Pool.PoolLeR` by adding preservation of `StuckAt` at each
environment endpoint to the four clauses of `PoolLe`. `LeR` includes
validity of both trees for the universal return post and a common stop
post. `LeRet` takes the empty stop post. `EquivR` uses both directions.

| Rule | Main premises beyond W1, persistence, equivariance, no invention and formula equivariance |
| --- | --- |
| [R1 `LeRet.bind_left`](../../../Silmaril/SSA/KrishnaswamiRunSafety/Thread/PoolLeRSeq/Thms.lean) | Compare the prefixes with the empty stop post. Support the continuation and supply run validity of both composites with the desired stop post. |
| [R2 `LeR.bind_right` and `LeR.node`](../../../Silmaril/SSA/KrishnaswamiRunSafety/Thread/PoolLeRCong/Thms.lean) | The common prefix must be tree-safe. Both posts grow with the name set. Support both continuations and compare them at supported returns satisfying the post, at each larger name set. |

For independent applications to joins and detaches, see the
[handle-order comparison](comparisons/handle-order.md).

## Observation after an exchange

[StageErase](../../../Silmaril/SSA/KrishnaswamiRunSafety/RA/Atomic/StageErase/Thms.lean)
studies erasure that retains protocol cells, including unique splitting.
[GhostLift](../../../Silmaril/SSA/KrishnaswamiRunSafety/RA/Atomic/GhostLift/Thms.lean)
lifts heap families and identifies `machG` with the restriction of
`machW`. `outR_liftHom` compares the initial single-tree pools for a
supported input tree, arbitrary views and initial memory.
`ghostMach_viewGrows` requires W1 and growth of the underlying view.

[ObserveInst](../../../Silmaril/SSA/KrishnaswamiRunSafety/RA/Atomic/ObserveInst/Thms.lean)
checks two closed examples. `obsAt` returns 7 on every exit.
`obsLock` observes after a lock exchange and returns a bit on every
exit. Neither faults. These conclusions do not assert existence of an exit.

```lean
module

import Silmaril.SSA.KrishnaswamiRunSafety.RA.Atomic.ObserveInst.Thms

namespace SSA.RAV.Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

example (m : Mem 𝔸) (V : RA.View 𝔸) :
    let M := machW 𝔸 (Counting.IFam 𝔸)
    let u := (St.init (Tree.forget (obsLock (Counting.IFam 𝔸) (Counting.IFml 𝔸))), Views.init V)
    ¬ RPoolFaults M u m ∧ ∀ N x V' m', RPoolExitsV M u m N x V' m' → x = Val.num 0 ∨ x = Val.num 1 :=
  ⟨obsLock_not_faults m V, fun _ _ _ _ hx => obsLock_exits_bit hx⟩

end SSA.RAV.Atomic
```

## Reproduction

The [path table](delta-run-safety.tsv) records exact hashes and headers
for the 15 commits after `899e2461`, with source paths under
`lean/SSA/{Generic,SC,RA}`. The Lean tree is
`d8485f37d0af794d6f7204b9b0b674f03050541b`.
The notes tree is `fac92488f2e14c324b6846ec7ef9782a020c0699`.
Apply the longest matching component prefix in the
[name table](run-safety-names.tsv) to new source names.
Use the [previous lookup](krishnaswami-guarded.md#source-imports-and-checks)
for the remaining names.

The [umbrella](../../../Silmaril/SSA/KrishnaswamiRunSafety/Thms.lean)
reuses all 19,650 previous targets. The comparison checks all 741 imports,
19,827 public types (12,105 explicit theorems) and 2,960 non-proof
values structurally or by kernel definitional equality. It does not
compare proof terms for identity.

```sh
make check CHECK_TARGETS='+Silmaril.SSA.KrishnaswamiRunSafety.Thms'
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiRunSafety.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/RunSafety.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 746 \
  KrishnaswamiRunSafety KrishnaswamiGuarded KrishnaswamiSyntax KrishnaswamiPoolLaws \
  KrishnaswamiRuns KrishnaswamiValidity KrishnaswamiBridge KrishnaswamiMessage \
  KrishnaswamiCASUse KrishnaswamiProtocols KrishnaswamiCAS KrishnaswamiAtomic KrishnaswamiMarked \
  Krishnaswami599 Krishnaswami9BA KrishnaswamiB387 KrishnaswamiDec16 KrishnaswamiRevised \
  KrishnaswamiExtensions Krishnaswami
```
