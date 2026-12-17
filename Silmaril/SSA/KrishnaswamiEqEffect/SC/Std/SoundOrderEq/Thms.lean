module

public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Conc.SoundOrderEq.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.SoundOrder.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.SoundOrderEq.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Std/SoundOrderEq.lean`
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

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k}

theorem CDerOn.effR_eq_std {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab) (hRo : ∀ b, ¬ R b .roInv)
    {j : CJudg (thr 𝔸) (Vff77e904.SC.Std.eff 𝔸)} (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R j) :
    j.TySafeIn (Specified.Ref.scRunsSafety SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid) ∧ j.Eff :=
  Ref.CDerOn.effR_eq SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
    not_blocked (fun b h => (hA1 b h).elim) (hEE := hEE) hRo (fun h hv hv' => teqAt_ax h hv hv') h

theorem CDerOn.reg_effR_eq_std {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab) (hRo : ∀ b, ¬ R b .roInv) {μ : Mode}
    {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.reg μ L r P ε)) :
    V4b3f8f5b.SC.CEffRegR L r P ((Vff77e904.SC.Std.eff 𝔸).fx ε) :=
  (CDerOn.effR_eq_std (hEE := hEE) hA1 hRo h).2

theorem CDerOn.lab_effR_eq_std {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab) (hRo : ∀ b, ¬ R b .roInv) {μ : Mode}
    {k' : SSA.Std.sigD16.LTy} {t : CTm (thr 𝔸) Γ ξ k (.lab k')} {M : LTyR (thr 𝔸).parts Γ k'}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.lab μ L t M)) : V4b3f8f5b.SC.CEffLabR L t M :=
  (CDerOn.effR_eq_std (hEE := hEE) hA1 hRo h).2

theorem CDerOn.effR_part_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1) (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab)
    {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax R (.reg .part L r P ε)) :
    (Vff77e904.Ref.CJudg.reg .part L r P ε : CJudg (thr 𝔸) (Vff77e904.SC.Std.eff 𝔸)).Eff :=
  CDerOn.effR_std hA1 hR hR' h

theorem CDerOn.effR_agree_std {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hRo : ∀ b, ¬ R b .roInv) (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab)
    {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.reg .part L r P ε)) :
    (CDerOn.effR_eq_std hA1 ⟨hR _, hR' _⟩ hRo h).2 = CDerOn.effR_std hA1 hR hR' h ∧
      V4b3f8f5b.SC.CEffRegR L r P ((Vff77e904.SC.Std.eff 𝔸).fx ε) :=
  ⟨rfl, CDerOn.effR_std hA1 hR hR' h⟩

end

end SC.Std

end SSA.Va743ddf4
