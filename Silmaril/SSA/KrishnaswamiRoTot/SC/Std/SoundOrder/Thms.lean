module

public import Silmaril.SSA.KrishnaswamiLift.SC.Std.SoundOrder.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.SoundOrder.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Std/SoundOrder.lean` at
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

theorem CDerOn.reg_effR_std {Ax : CAx (thr 𝔸)} {R : Bool → CRule → Prop}
    (hRo : CRule.NoRo R)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {μ : Mode}
    {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg μ L r P ε)) :
    V4b3f8f5b.SC.CEffRegR L r P ((eff 𝔸).fx ε) :=
  V029ee33c.Ref.CDerOn.reg_effR equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (Vff77e904.SC.Std.eff_actValid 𝔸)
    not_blocked hRo hR hR' h

theorem CDerOn.lab_effR_std {Ax : CAx (thr 𝔸)} {R : Bool → CRule → Prop}
    (hRo : CRule.NoRo R)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {μ : Mode} {k' : sigD16.LTy}
    {t : CTm (thr 𝔸) Γ ξ k (.lab k')} {M : LTyR (thr 𝔸).parts Γ k'}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.lab μ L t M)) : V4b3f8f5b.SC.CEffLabR L t M :=
  V029ee33c.Ref.CDerOn.lab_effR equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (Vff77e904.SC.Std.eff_actValid 𝔸)
    not_blocked hRo hR hR' h

end

end SSA.V029ee33c.SC.Std
