module

public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqPoolR.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqPoolHolesR.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqPoolRLaw.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqPoolRoCutLaw.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EqExample.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPoolRoCut.lean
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

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- `discard`, `duplicate` and `commute-ro` at the standard model. -/
theorem poolRoLawsS_proved : PoolRoLawsS (thr 𝔸) (effSem 𝔸) (eff 𝔸) :=
  poolRoLawsS SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16

/-- **The equality of pools of the standard model satisfies the laws that are not laws of threads
and locks**, with the heap equations as its axioms. -/
theorem sat_poolEq_inner_proved : SC.EqSem.Sat (RunOrder.SC.Std.poolEq 𝔸) (effSem 𝔸) (eff 𝔸) (ax 𝔸) false :=
  sat_ofPool_inner SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 not_blocked SSA.Std.localActD16
    fun h hv hv' => Designated.SC.Std.poolEqAtR_ax h hv hv'

/-- **(T2) at the standard model, for pools**, for an equation derived with no law of threads and
locks, with any rules but `acquire₁`, `eq-effect`, `det` and `fix-unif` too: it holds of the
equality of pools.  `hA1`: `R` has not the rule `acquire₁`. -/
theorem CEq.sound_std_inner {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (Ref.CEqJ.judg false j)) : j.Holds (RunOrder.SC.Std.poolEq 𝔸) :=
  CDerOn.eq_sound_pool_inner SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 not_blocked SSA.Std.localActD16 specs_valid
    (eff_actValid 𝔸) (fun h hv hv' => teqAt_ax h hv hv') (fun b h => (hA1 b h).elim) h

/-- An equation between regions of the standard model derived with no law of threads and locks,
with any rules: both sides are valid, and their pools show the same at each part of the
precondition. -/
theorem CEq.poolEqAtS_std_inner {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg false L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolEqAt r r' P := by
  obtain ⟨hv, hv', hp⟩ := RunOrder.SC.Std.ceqReg_poolEq_iff.1 (CEq.sound_std_inner hA1 (j := .reg L r r' P) h)
  exact ⟨hv, hv', hp.poolEqAt⟩

/-- (T2) on the equation of `SC/Std/EqExample.lean`: both programs are valid, and their pools show
the same at each part of `obs(⊤, ∅)`. -/
theorem prog3_poolS_proved :
    CValidReg lty7 (prog3 (𝔸 := 𝔸)) (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) ∧
      CValidReg lty7 (exit7 (𝔸 := 𝔸)) (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) ∧
      Designated.SC.PoolEqAt (prog3 (𝔸 := 𝔸)) exit7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) :=
  CEq.poolEqAtS_std_inner (fun _ h => h.1.2 rfl) (prog3_eq false)

/-- The equality of pools of the standard model satisfies every law, from the laws of threads and
locks on runs. -/
theorem sat_poolEq_of_thr (hThr : PoolThreadLaws (thr 𝔸) (effSem 𝔸) (eff 𝔸)) :
    SC.EqSem.Sat (RunOrder.SC.Std.poolEq 𝔸) (effSem 𝔸) (eff 𝔸) (ax 𝔸) true :=
  sat_ofPool SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 not_blocked SSA.Std.localActD16
    (fun h hv hv' => Designated.SC.Std.poolEqAtR_ax h hv hv') hThr

theorem CEq.sound_std_of_thr {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    (hThr : PoolThreadLaws (thr 𝔸) (effSem 𝔸) (eff 𝔸)) {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (Ref.CEqJ.judg true j)) : j.Holds (RunOrder.SC.Std.poolEq 𝔸) :=
  CDerOn.eq_sound_pool_thr_seg SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
    (fun h hv hv' => teqAt_ax h hv hv') (fun b h => (hA1 b h).elim)
    (fun _ => sat_poolEq_of_thr hThr) hDet hU h

/-- A derived equation between regions of the standard model: both sides are valid, and their
pools show the same at each part of the precondition, from the laws of threads and locks. -/
theorem CEq.poolEqAtS_std_of_thr {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    (hThr : PoolThreadLaws (thr 𝔸) (effSem 𝔸) (eff 𝔸)) {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolEqAt r r' P := by
  obtain ⟨hv, hv', hp⟩ :=
    RunOrder.SC.Std.ceqReg_poolEq_iff.1 (CEq.sound_std_of_thr hA1 hDet hU hThr (j := .reg L r r' P) h)
  exact ⟨hv, hv', hp.poolEqAt⟩

end SC.Std

end SSA.Vff77e904
