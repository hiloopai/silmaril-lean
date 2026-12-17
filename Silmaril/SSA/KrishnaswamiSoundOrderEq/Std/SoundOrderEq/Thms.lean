module

public import Silmaril.SSA.KrishnaswamiSoundOrderEq.Conc.SoundOrderEq.Thms
public import Silmaril.SSA.KrishnaswamiEffectGen.Std.SoundOrder.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqPoolRoCut.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/SoundOrderEq.lean
   Revision 3e0e589565ee1810ba65365ae8e9dcc325f5510f.
   See docs/ssa/ssa-v2/krishnaswami-sound-order-eq.md. -/

/-! The heap axiom family satisfies the typed equality premise. -/

public section

namespace SSA.Designated.SC.Std

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open _root_.SSA.Designated.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k}

theorem CDerOn.effR_eq_std {R : Bool → CRuleD16 → Prop}
    (hDS : DetSeq (thr 𝔸)) (hDF : DetLoop (thr 𝔸)) (hRo : ∀ b, ¬ R b .roInv)
    {j : CJudg (thr 𝔸) (eff 𝔸)} (h : RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) :
    Lockset.Ref.CJudg.TySafeIn (Specified.Ref.scRunsSafety equivariantD16 noInventD16 Heap.w1 localActD16
      specs_valid) j ∧ CJudg.EffR j :=
  RunOrder.Ref.CDerOn.effR_eq equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff_actValid 𝔸)
    not_blocked hDS hDF hRo (fun h hv hv' => teqAt_ax h hv hv') h

theorem CDerOn.reg_effR_eq_std {R : Bool → CRuleD16 → Prop}
    (hDS : DetSeq (thr 𝔸)) (hDF : DetLoop (thr 𝔸)) (hRo : ∀ b, ¬ R b .roInv) {μ : Mode}
    {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.reg μ L r P ε)) :
    CEffRegR L r P ((eff 𝔸).fx ε) :=
  (CDerOn.effR_eq_std hDS hDF hRo h).2

theorem CDerOn.lab_effR_eq_std {R : Bool → CRuleD16 → Prop}
    (hDS : DetSeq (thr 𝔸)) (hDF : DetLoop (thr 𝔸)) (hRo : ∀ b, ¬ R b .roInv) {μ : Mode}
    {k' : sigD16.LTy} {t : CTm (thr 𝔸) Γ ξ k (.lab k')} {M : LTyR (thr 𝔸).parts Γ k'}
    (h : RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.lab μ L t M)) : CEffLabR L t M :=
  (CDerOn.effR_eq_std hDS hDF hRo h).2

/-- The partial region projection also follows from segment soundness. Here the axiom
family is arbitrary and both inner equation-to-effect rules are disabled. -/
theorem CDerOn.effR_part_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε)) :
    (CJudg.reg .part L r P ε : CJudg (thr 𝔸) (eff 𝔸)).EffR :=
  CDerOn.effR_std hR hR' h

/-- On their common domain the two proofs certify the same effect proposition. -/
theorem CDerOn.effR_agree_std {R : Bool → CRuleD16 → Prop}
    (hRo : ∀ b, ¬ R b .roInv) (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.reg .part L r P ε)) :
    (∀ (hDS : DetSeq (thr 𝔸)) (hDF : DetLoop (thr 𝔸)),
        (CDerOn.effR_eq_std hDS hDF hRo h).2 = CDerOn.effR_std hR hR' h) ∧
      CEffRegR L r P ((eff 𝔸).fx ε) :=
  ⟨fun _ _ => rfl, CDerOn.effR_std hR hR' h⟩

end

end SSA.Designated.SC.Std

namespace SSA.SC.Std.CDerOn
export _root_.SSA.Designated.SC.Std.CDerOn
  (effR_eq_std reg_effR_eq_std lab_effR_eq_std effR_part_std effR_agree_std)
end SSA.SC.Std.CDerOn
