module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqTEqPoolR.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.SoundOrder.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/SoundOrderEq.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T}

theorem CDerOn.proof_effR_eq {R : Bool → CRuleD16 → Prop}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) (hRo : ∀ b, ¬ R b .roInv)
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)
    {j : CJudg T 𝓔} (h : CDerOn Sg.lift 𝓔 Ax R j) :
    j.TySafeIn (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) ∧ j.Eff :=
  CDerOn.effR hE hI hW1 hL hSg h𝓔 hnb hRo
    (fun _ {_ _ _ L r r' P} h' γ q hq D hD hqD =>
      ((CDerOn.eq_sound_pool_inner hE hI hW1 hnb hL hSg h𝓔 hAx hA1 (j := .reg L r r' P) h')
        γ q hq D hD hqD).2.2.1)
    (fun _ {_ _ _ _ L t t' M} h' γ e q hq D hD hqD =>
      ((CDerOn.eq_sound_pool_inner hE hI hW1 hnb hL hSg h𝓔 hAx hA1 (j := .lab L t t' M) h')
        γ e q hq D hD hqD).2.2.1)
    h

end Ref

end SSA.Vff77e904
