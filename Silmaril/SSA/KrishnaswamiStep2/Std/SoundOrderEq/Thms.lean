module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.EqTEq.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.SoundOrderEq.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EffOrder.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/SoundOrderEq.lean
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

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k}

/-- **Soundness for the effect clause on the order on runs, at the standard model**: a judgement
derivable with rules that have no `ro-inv`, with `eq-effect`, has its safety clause with validity on
runs and, if it is a typing, the effect clause on the order. -/
theorem CDerOn.effR_eq_std {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1) (hRo : ∀ b, ¬ R b .roInv)
    {j : CJudg (thr 𝔸) (eff 𝔸)} (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) :
    j.TySafeIn (Specified.Ref.scRunsSafety SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid) ∧ j.Eff :=
  Ref.CDerOn.effR_eq SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
    not_blocked (fun b h => (hA1 b h).elim) hRo (fun h hv hv' => teqAt_ax h hv hv') h

/-- **A typed region has the effect clause on the order on runs, by the rules on the order**: in
either mode, with `eq-effect`, for rules without `ro-inv`. -/
theorem CDerOn.reg_effR_eq_std {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1) (hRo : ∀ b, ¬ R b .roInv) {μ : Mode}
    {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.reg μ L r P ε)) :
    V4b3f8f5b.SC.CEffRegR L r P ((eff 𝔸).fx ε) :=
  (CDerOn.effR_eq_std hA1 hRo h).2

/-- **A typed label term has the effect clause on the order on runs, by the rules on the order.** -/
theorem CDerOn.lab_effR_eq_std {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1) (hRo : ∀ b, ¬ R b .roInv) {μ : Mode}
    {k' : SSA.Std.sigD16.LTy} {t : CTm (thr 𝔸) Γ ξ k (.lab k')} {M : LTyR (thr 𝔸).parts Γ k'}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.lab μ L t M)) : V4b3f8f5b.SC.CEffLabR L t M :=
  (CDerOn.effR_eq_std hA1 hRo h).2

/-- **The bridge, in the form of the theorem.**  For a typing of the partial mode derived without
`eq-effect`, the effect clause of the judgement on the order, `CJudg.Eff`, from the clause on
segments by (E5): no hypothesis on `det`, and the rules may have `ro-inv`. -/
theorem CDerOn.effR_part_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1) (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε)) :
    (CJudg.reg .part L r P ε : CJudg (thr 𝔸) (eff 𝔸)).Eff :=
  CDerOn.effR_std hA1 hR hR' h

theorem CDerOn.effR_agree_std {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hRo : ∀ b, ¬ R b .roInv) (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.reg .part L r P ε)) :
    (CDerOn.effR_eq_std hA1 hRo h).2 = CDerOn.effR_std hA1 hR hR' h ∧
      V4b3f8f5b.SC.CEffRegR L r P ((eff 𝔸).fx ε) :=
  ⟨rfl, CDerOn.effR_std hA1 hR hR' h⟩

end

end SC.Std

end SSA.Vff77e904
