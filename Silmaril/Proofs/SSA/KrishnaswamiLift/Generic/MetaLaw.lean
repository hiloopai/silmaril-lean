module

public import Silmaril.SSA.KrishnaswamiLift.Generic.Defs
public import Silmaril.SSA.KrishnaswamiStep2.Conc.MetaLaw.Thms
public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.MetaFrame.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaLaw.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.Ref

open Designated Designated.Ref Nom SepAlg
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Specified.Ref (OpSpecs)
open scoped Pointwise ProdAlg

local macro "side_frame" : tactic =>
  `(tactic| first
    | assumption
    | (intro γ hne
       apply_assumption
       first
         | exact Assn.nonempty_of_star hne
         | exact Assn.nonempty_of_star_frame hne))

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : OpSpecs T} {Ax : CAx T}
  {Γ : Ctx S}
      {ξ : Comp Γ}

theorem Proofs.CJudg.FrameImage.of {Ty : CJudg T 𝓔 → Prop} {j : CJudg T 𝓔} (h : Ty j) :
    Vff77e904.Ref.CJudg.FrameImage Ty j := by
  have h' := Vff77e904.Ref.CJudg.FrameImage.mk (Assn.emp : CAssn T j.ctx) h
  rwa [Vff77e904.Ref.CJudg.star_emp] at h'

theorem Proofs.CJudg.FrameImage.reg {Ty : CJudg T 𝓔 → Prop} {μ : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ} (F : CAssn T Γ)
    (h : Ty (.reg μ L r P ε)) : Vff77e904.Ref.CJudg.FrameImage Ty (.reg μ (L.star F) r (P.star F) ε) :=
  Vff77e904.Ref.CJudg.FrameImage.mk (j := .reg μ L r P ε) F h

theorem Proofs.CLaw.frameClosed (hAx : CAx.FrameClosed Ax) : Vff77e904.Ref.CLaw.FrameClosed 𝓔 Ax := by
  intro Ty b Γ ξ l L r r' P F h
  cases h with
  | ax h => exact .ax (hAx F h)
  | observe => exact .observe _ _ (by side_frame) (Assn.star_entails_star_top ‹_›)
  | forkFirst =>
    rule_by_tag SSA.Vff77e904.Ref.CLaw <;> first
      | assumption
      | exact Assn.IsPure.of_star ‹Assn.IsPure _› ‹_›
      | exact Proofs.CJudg.FrameImage.of ‹_›
  | forkPast =>
    rw [star_assoc]
    rule_by_tag SSA.Vff77e904.Ref.CLaw <;> first | assumption | exact Proofs.CJudg.FrameImage.reg F ‹_›
  | acquireRelease =>
    rw [star_assoc]
    rule_by_tag SSA.Vff77e904.Ref.CLaw
  | discard | duplicate =>
    rule_by_tag SSA.Vff77e904.Ref.CLaw <;> first | assumption | exact Proofs.CJudg.FrameImage.reg F ‹_›
  | commuteRo r h₁ hro₁ h₂ hro₂ =>
    exact .commuteRo r (Proofs.CJudg.FrameImage.reg F h₁) hro₁ (Proofs.CJudg.FrameImage.reg F h₂) hro₂
  | _ => rule_by_tag SSA.Vff77e904.Ref.CLaw

end SSA.V2cf150ea.Ref
