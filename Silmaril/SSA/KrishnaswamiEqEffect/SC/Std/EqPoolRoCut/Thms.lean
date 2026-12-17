module

public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Conc.EqPoolHolesR.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EqPoolRoCut.Thms
import Silmaril.Proofs.SSA.KrishnaswamiEqEffect.SC.Std.EqPoolRoCut

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Std/EqPoolRoCut.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Va743ddf4.Ref
open _root_.SSA.Designated.SC.Std
open _root_.SSA.Vff77e904.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem CEq.sound_std_inner {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (Ref.CEqJ.judg false j)) : j.Holds (RunOrder.SC.Std.poolEq 𝔸) :=
  CDerOn.eq_sound_pool_inner SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 not_blocked SSA.Std.localActD16 specs_valid
    (eff_actValid 𝔸) (fun h hv hv' => teqAt_ax h hv hv') (fun b h => (hA1 b h).elim) hEE h

theorem CEq.poolEqAtS_std_inner {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.eqReg false L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolEqAt r r' P := by
  obtain ⟨hv, hv', hp⟩ := RunOrder.SC.Std.ceqReg_poolEq_iff.1 (CEq.sound_std_inner (hEE := hEE) hA1 (j := .reg L r r' P) h)
  exact ⟨hv, hv', hp.poolEqAt⟩

theorem prog3_poolS_proved :
    CValidReg lty7 (prog3 (𝔸 := 𝔸)) (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) ∧
      CValidReg lty7 (exit7 (𝔸 := 𝔸)) (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) ∧
      Designated.SC.PoolEqAt (prog3 (𝔸 := 𝔸)) exit7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) :=
  CEq.poolEqAtS_std_inner (fun _ h => h.1.2 rfl) ⟨by decide, by decide⟩ (prog3_eq false)

theorem CEq.sound_std_of_thr {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    (hThr : Vff77e904.Ref.PoolThreadLaws (thr 𝔸) (effSem 𝔸) (Vff77e904.SC.Std.eff 𝔸)) {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (Ref.CEqJ.judg true j)) : j.Holds (RunOrder.SC.Std.poolEq 𝔸) :=
  CEq.proof_sound_std_of_thr hA1 hEE hDet hU hThr h

theorem CEq.poolEqAtS_std_of_thr {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    (hThr : Vff77e904.Ref.PoolThreadLaws (thr 𝔸) (effSem 𝔸) (Vff77e904.SC.Std.eff 𝔸)) {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolEqAt r r' P := by
  obtain ⟨hv, hv', hp⟩ :=
    RunOrder.SC.Std.ceqReg_poolEq_iff.1 (CEq.sound_std_of_thr (hEE := hEE) hA1 hDet hU hThr (j := .reg L r r' P) h)
  exact ⟨hv, hv', hp.poolEqAt⟩

end SC.Std

end SSA.Va743ddf4
