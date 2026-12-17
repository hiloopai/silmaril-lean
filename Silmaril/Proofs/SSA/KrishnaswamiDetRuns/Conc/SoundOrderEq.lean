module

public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqTEqPoolR.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.SoundOrder.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/SoundOrderEq.lean
   Revision 4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V4b3f8f5b.Ref

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T}

variable {R : Bool → CRuleD16 → Prop}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
  (hRo : ∀ b, ¬ R b .roInv)
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hE hI hW1 hL hSg h𝓔 hnb hRo hAx

theorem CDerOn.proof_effR_eq {j : CJudg T 𝓔} (h : RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R j) :
    Lockset.Ref.CJudg.TySafeIn (Specified.Ref.scRunsSafety hE hI hW1 hL hSg) j ∧ CJudg.EffR j :=
  CDerOn.effR hE hI hW1 hL hSg h𝓔 hnb hRo
    (fun _ {_ _ _ L r r' P} h' γ q hq D hD hqD =>
      ((RunOrder.Ref.CDerOn.eq_sound_poolR_inner hE hI hW1 hnb hL hSg h𝓔 hAx (j := .reg L r r' P) h')
        γ q hq D hD hqD).2.2.1)
    (fun _ {_ _ _ _ L t t' M} h' γ e q hq D hD hqD =>
      ((RunOrder.Ref.CDerOn.eq_sound_poolR_inner hE hI hW1 hnb hL hSg h𝓔 hAx (j := .lab L t t' M) h')
        γ e q hq D hD hqD).2.2.1)
    h

end SSA.V4b3f8f5b.Ref
