module

public import Silmaril.SSA.KrishnaswamiLift.SC.Std.Defs
public import Silmaril.SSA.KrishnaswamiLift.SC.Std.EffOrder.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.SoundOrderEq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/SoundOrderEq.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.SC.Std

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open SSA.Ref (CRuleD16)
open SSA.V60339516.Ref (CDerOn)
open SSA.Vff77e904.Ref (CJudg)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k}

/-- Safety and the effect on runs with eq-effect allowed. -/
theorem CDerOn.effR_eq_std {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1) (hRo : ∀ b, ¬ R b .roInv)
    {j : CJudg (thr 𝔸) (eff 𝔸)} (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) :
    j.TySafeIn (Specified.Ref.scRunsSafety equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid) ∧ j.Eff :=
  Vff77e904.SC.Std.CDerOn.effR_eq_std hA1 hRo h.toPrevious

/-- The effect on runs of a region typed in either mode. -/
theorem CDerOn.reg_effR_eq_std {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1) (hRo : ∀ b, ¬ R b .roInv) {μ : Mode}
    {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.reg μ L r P ε)) :
    V4b3f8f5b.SC.CEffRegR L r P ((eff 𝔸).fx ε) :=
  (CDerOn.effR_eq_std hA1 hRo h).2

/-- The effect on runs of a label typed in either mode. -/
theorem CDerOn.lab_effR_eq_std {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1) (hRo : ∀ b, ¬ R b .roInv) {μ : Mode}
    {k' : sigD16.LTy} {t : CTm (thr 𝔸) Γ ξ k (.lab k')} {M : LTyR (thr 𝔸).parts Γ k'}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.lab μ L t M)) : V4b3f8f5b.SC.CEffLabR L t M :=
  (CDerOn.effR_eq_std hA1 hRo h).2

/-- State the partial segment bridge using the judgement's effect clause. -/
theorem CDerOn.effR_part_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1) (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε)) :
    (CJudg.reg .part L r P ε : CJudg (thr 𝔸) (eff 𝔸)).Eff :=
  CDerOn.effR_std hA1 hR hR' h

/-- Both routes give proofs of the same run effect on their common rule set. -/
theorem CDerOn.effR_agree_std {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hRo : ∀ b, ¬ R b .roInv) (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.reg .part L r P ε)) :
    (CDerOn.effR_eq_std hA1 hRo h).2 = CDerOn.effR_std hA1 hR hR' h ∧
      V4b3f8f5b.SC.CEffRegR L r P ((eff 𝔸).fx ε) :=
  ⟨rfl, CDerOn.effR_std hA1 hR hR' h⟩

end SSA.V2cf150ea.SC.Std
