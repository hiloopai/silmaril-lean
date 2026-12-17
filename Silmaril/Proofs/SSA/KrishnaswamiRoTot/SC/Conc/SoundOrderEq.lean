module

public import Silmaril.SSA.KrishnaswamiLift.SC.Conc.SoundOrderEq.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.EqTEqPoolR.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.SoundOrder.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Conc/SoundOrderEq.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.Ref

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T}

theorem CDerOn.proof_effR_eq {R : Bool → CRule → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab) (hRo : CRule.NoRo R)
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) :
    j.TySafeIn (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) ∧ j.Eff :=
  CDerOn.effR hE hI hW1 hL hSg h𝓔 hnb hRo
    (fun b hc {_ _ _ L r r' P} h' γ q hq D hD hqD => by
      cases b with
      | true => exact absurd hc hEE.1
      | false =>
        exact ((CDerOn.eq_sound_pool_inner hE hI hW1 hnb hL hSg h𝓔 hAx hA1 hEE
          (j := .reg L r r' P) h') γ q hq D hD hqD).2.2.1)
    (fun b hc {_ _ _ _ L t t' M} h' γ e q hq D hD hqD => by
      cases b with
      | true => exact absurd hc hEE.2
      | false =>
        exact ((CDerOn.eq_sound_pool_inner hE hI hW1 hnb hL hSg h𝓔 hAx hA1 hEE
          (j := .lab L t t' M) h') γ e q hq D hD hqD).2.2.1)
    h

end SSA.V029ee33c.Ref
