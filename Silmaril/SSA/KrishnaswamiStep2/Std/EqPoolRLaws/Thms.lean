module

public import Silmaril.SSA.KrishnaswamiStep2.Std.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Thread.PoolLawGoalsR.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPoolRLaws.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Vff77e904.Ref
open _root_.SSA.Designated.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}

/-- `discard`, `duplicate` and `commute-ro` on runs, at the standard model. -/
theorem poolRoLaws_proved : PoolRoLaws (thr 𝔸) (effSem 𝔸) (eff 𝔸) :=
  poolRoLaws SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 not_blocked SSA.Std.localActD16

/-- An equation between regions of the standard model derived with no law of threads and locks,
with any rules: both sides are valid, and their pools are equal on runs at each part of the
precondition. -/
theorem CEq.poolEqAt_std_inner {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    {L : LTyR (thr 𝔸).parts Γ k}
    {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg false L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolEqAtR r r' P :=
  RunOrder.SC.Std.ceqReg_poolEq_iff.1 (CEq.sound_std_inner hA1 (j := .reg L r r' P) h)

/-- (T2) on runs on the equation of `SC/Std/EqExample.lean`: both programs are valid, and their pools
are equal on runs at each part of `obs(⊤, ∅)`. -/
theorem prog3_pool_proved :
    CValidReg lty7 (prog3 (𝔸 := 𝔸)) (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) ∧
      CValidReg lty7 (exit7 (𝔸 := 𝔸)) (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) ∧
      Designated.SC.PoolEqAtR (prog3 (𝔸 := 𝔸)) exit7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) :=
  CEq.poolEqAt_std_inner (fun _ h => h.1.2 rfl) (prog3_eq false)

/-- **The laws of threads and locks hold on runs of the pools of the standard model**: the
fourteen goals. -/
theorem poolThreadLaws_std : PoolThreadLaws (thr 𝔸) (effSem 𝔸) (eff 𝔸) :=
  poolThreadLaws SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 not_blocked (effSem 𝔸) (eff 𝔸)

/-- **Every law, for pools on runs, at the standard model**: for each instance of a law whose two
sides are valid, the pools of the two sides are equal on runs at each part of the precondition.
There is no hypothesis. -/
theorem poolEqAt_law_std {L : LTyR (thr 𝔸).parts Γ k} {s s' : CTm (thr 𝔸) Γ ξ k .reg}
    {P : CAssn (thr 𝔸) Γ}
    (hl : CLaw (eff 𝔸) (ax 𝔸) (fun j => j.ValidSeg (effSem 𝔸)) true L s s' P)
    (hv : CValidReg L s P) (hv' : CValidReg L s' P) : Designated.SC.PoolEqAtR s s' P :=
  poolEqAt_law SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 not_blocked SSA.Std.localActD16
    (fun h hv hv' => Designated.SC.Std.poolEqAtR_ax h hv hv') poolThreadLaws_std hl hv hv'

end SC.Std

end SSA.Vff77e904
