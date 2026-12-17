module

public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.SoundOrderEq.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Std.SoundOrder.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/SoundOrderEq.lean
   Revision 4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V4b3f8f5b.SC.Std

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Designated.SC.Std
open _root_.SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k}

/-- The heap validates the typed axiom agreement. Only read-only invariance is excluded. -/
theorem CDerOn.effR_eq_std {R : Bool → CRuleD16 → Prop}
    (hRo : ∀ b, ¬ R b .roInv)
    {j : CJudg (thr 𝔸) (eff 𝔸)} (h : RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) :
    Lockset.Ref.CJudg.TySafeIn (Specified.Ref.scRunsSafety equivariantD16 noInventD16 Heap.w1 localActD16
      specs_valid) j ∧ Ref.CJudg.EffR j :=
  Ref.CDerOn.effR_eq equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff_actValid 𝔸)
    not_blocked hRo (fun h hv hv' => teqAt_ax h hv hv') h

theorem CDerOn.reg_effR_eq_std {R : Bool → CRuleD16 → Prop}
    (hRo : ∀ b, ¬ R b .roInv) {μ : Mode}
    {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.reg μ L r P ε)) :
    CEffRegR L r P ((eff 𝔸).fx ε) :=
  (CDerOn.effR_eq_std hRo h).2

theorem CDerOn.lab_effR_eq_std {R : Bool → CRuleD16 → Prop}
    (hRo : ∀ b, ¬ R b .roInv) {μ : Mode}
    {k' : sigD16.LTy} {t : CTm (thr 𝔸) Γ ξ k (.lab k')} {M : LTyR (thr 𝔸).parts Γ k'}
    (h : RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.lab μ L t M)) : CEffLabR L t M :=
  (CDerOn.effR_eq_std hRo h).2

theorem CDerOn.effR_part_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε)) :
    Ref.CJudg.EffR (CJudg.reg .part L r P ε : CJudg (thr 𝔸) (eff 𝔸)) :=
  CDerOn.effR_std hR hR' h

/-- The segment bridge and direct proof of the effect agree on their common partial domain. -/
theorem CDerOn.effR_agree_std {R : Bool → CRuleD16 → Prop}
    (hRo : ∀ b, ¬ R b .roInv) (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.reg .part L r P ε)) :
    (CDerOn.effR_eq_std hRo h).2 = CDerOn.effR_std hR hR' h ∧
      CEffRegR L r P ((eff 𝔸).fx ε) :=
  ⟨rfl, CDerOn.effR_std hR hR' h⟩

end

end SSA.V4b3f8f5b.SC.Std
