module

public import Silmaril.SSA.KrishnaswamiLift.SC.Std.SoundOrderEq.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.SoundOrderEq.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.EffOrder.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Std/SoundOrderEq.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k}

theorem CDerOn.effR_eq_std {R : Bool → CRule → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab) (hRo : CRule.NoRo R)
    {j : CJudg (thr 𝔸) (eff 𝔸)} (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) :
    j.TySafeIn (Specified.Ref.scRunsSafety equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid) ∧ j.Eff :=
  V029ee33c.Ref.CDerOn.effR_eq equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (Vff77e904.SC.Std.eff_actValid 𝔸)
    not_blocked (fun b h => (hA1 b h).elim) (hEE := hEE) hRo (fun h hv hv' => teqAt_ax h hv hv') h

theorem CDerOn.reg_effR_eq_std {R : Bool → CRule → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab) (hRo : CRule.NoRo R) {μ : Mode}
    {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.reg μ L r P ε)) :
    V4b3f8f5b.SC.CEffRegR L r P ((eff 𝔸).fx ε) :=
  (CDerOn.effR_eq_std (hEE := hEE) hA1 hRo h).2

theorem CDerOn.lab_effR_eq_std {R : Bool → CRule → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab) (hRo : CRule.NoRo R) {μ : Mode}
    {k' : sigD16.LTy} {t : CTm (thr 𝔸) Γ ξ k (.lab k')} {M : LTyR (thr 𝔸).parts Γ k'}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.lab μ L t M)) : V4b3f8f5b.SC.CEffLabR L t M :=
  (CDerOn.effR_eq_std (hEE := hEE) hA1 hRo h).2

theorem CDerOn.effR_part_std {Ax : CAx (thr 𝔸)} {R : Bool → CRule → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1) (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab)
    {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε)) :
    (Vff77e904.Ref.CJudg.reg .part L r P ε : CJudg (thr 𝔸) (eff 𝔸)).Eff :=
  CDerOn.effR_std hA1 hR hR' h

theorem CDerOn.effR_agree_std {R : Bool → CRule → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hRo : CRule.NoRo R) (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab)
    {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.reg .part L r P ε)) :
    (CDerOn.effR_eq_std hA1 ⟨hR _, hR' _⟩ hRo h).2 = CDerOn.effR_std hA1 hR hR' h ∧
      V4b3f8f5b.SC.CEffRegR L r P ((eff 𝔸).fx ε) :=
  ⟨rfl, CDerOn.effR_std hA1 hR hR' h⟩

end

end SSA.V029ee33c.SC.Std
