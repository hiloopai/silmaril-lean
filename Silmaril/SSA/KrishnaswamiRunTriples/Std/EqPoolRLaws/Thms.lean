module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.EqPoolR.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Std.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Conc.EqPoolRLaw.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Conc.EqTEqPoolR.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.Thread.PoolLawGoalsR.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPoolRLaws.lean
   Revision 1437ced5a34f59ff638b18c8e1dd785e2d748ac7. See docs/ssa/ssa-v2/krishnaswami-run-triples.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}

/-- **The heap equations, for pools on runs, by the bridge.** -/
theorem poolEqAtR_ax {L : LTyR (thr 𝔸).parts Γ k}
    {s s' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} (h : ax 𝔸 L s s' P)
    (hv : CValidReg L s P) (hv' : CValidReg L s' P) : PoolEqAtR s s' P :=
  AgreeAt.poolEqAtR equivariantD16 noInventD16 Heap.w1 not_blocked localActD16 (agreeAt_ax h) hv hv'

/-- `discard`, `duplicate` and `commute-ro` on runs, at the standard model. -/
theorem poolRoLawsR_proved : PoolRoLawsR (thr 𝔸) (effSem 𝔸) (eff 𝔸) :=
  poolRoLawsR equivariantD16 noInventD16 Heap.w1 not_blocked localActD16

/-- **The equality of pools on runs of the standard model satisfies the laws that are not laws of
threads and locks**, with the heap equations as its axioms. -/
theorem sat_poolEqR_inner_proved : (poolEqR 𝔸).Sat (effSem 𝔸) (eff 𝔸) (ax 𝔸) false :=
  sat_ofPoolR_inner equivariantD16 noInventD16 Heap.w1 not_blocked localActD16
    fun h hv hv' => poolEqAtR_ax h hv hv'

/-- **(T2) at the standard model, for pools on runs**, for an equation derived with no law of threads
and locks, with any rules, `eq-effect`, `det` and `fix-unif` too: it holds of the equality of pools
on runs.  There is no hypothesis. -/
theorem CEq.sound_std_innerR {R : Bool → CRuleD16 → Prop} {j : CEqJ (thr 𝔸)}
    (h : _root_.SSA.Lockset.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (j.judg false)) : j.Holds (poolEqR 𝔸) :=
  _root_.SSA.Lockset.Ref.CDerOn.eq_sound_poolR_inner equivariantD16 noInventD16 Heap.w1 not_blocked localActD16 specs_valid
    (eff_actValid 𝔸) (fun h hv hv' => teqAt_ax h hv hv') h

/-- An equation between regions of the standard model derived with no law of threads and locks,
with any rules: both sides are valid, and their pools are equal on runs at each part of the
precondition. -/
theorem CEq.poolEqAtR_std_inner {R : Bool → CRuleD16 → Prop} {L : LTyR (thr 𝔸).parts Γ k}
    {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : _root_.SSA.Lockset.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg false L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ PoolEqAtR r r' P :=
  _root_.SSA.Lockset.Ref.CDerOn.poolEqAtR_inner equivariantD16 noInventD16 Heap.w1 not_blocked localActD16 specs_valid
    (eff_actValid 𝔸) (fun h hv hv' => teqAt_ax h hv hv') h

/-- (T2) on runs on the equation of `SC/Std/EqExample.lean`: both programs are valid, and their pools
are equal on runs at each part of `obs(⊤, ∅)`. -/
theorem prog3_poolR_proved :
    CValidReg lty7 (prog3 (𝔸 := 𝔸)) (Ref.obsA (thr 𝔸) [] ⊤ ∅) ∧
      CValidReg lty7 (exit7 (𝔸 := 𝔸)) (Ref.obsA (thr 𝔸) [] ⊤ ∅) ∧
      PoolEqAtR (prog3 (𝔸 := 𝔸)) exit7 (Ref.obsA (thr 𝔸) [] ⊤ ∅) :=
  CEq.poolEqAtR_std_inner (_root_.SSA.Lockset.SC.Std.prog3_eq false)

/-- **The laws of threads and locks that hold on runs hold of the pools of the standard model**:
the fourteen without `acquire-acquire`. -/
theorem poolThreadLawsR_std : PoolThreadLawsR (thr 𝔸) (effSem 𝔸) (eff 𝔸) :=
  poolThreadLawsR equivariantD16 noInventD16 Heap.w1 localActD16 not_blocked (effSem 𝔸) (eff 𝔸)

/-- **Every law but `acquire-acquire`, for pools on runs, at the standard model**: for each instance of
a law whose two sides are valid, the pools of the two sides are equal on runs at each part of the
precondition.  There is no hypothesis. -/
theorem poolEqAtR_law_std {L : LTyR (thr 𝔸).parts Γ k} {s s' : CTm (thr 𝔸) Γ ξ k .reg}
    {P : CAssn (thr 𝔸) Γ}
    (hl : CLaw (eff 𝔸) (ax 𝔸) (fun j => j.Valid (effSem 𝔸)) true L s s' P)
    (hna : ¬ IsAcquireAcquire s s') (hv : CValidReg L s P) (hv' : CValidReg L s' P) :
    PoolEqAtR s s' P :=
  poolEqAtR_law equivariantD16 noInventD16 Heap.w1 not_blocked localActD16
    (fun h hv hv' => poolEqAtR_ax h hv hv') poolThreadLawsR_std hl hna hv hv'

end SC.Std

end SSA.Designated
