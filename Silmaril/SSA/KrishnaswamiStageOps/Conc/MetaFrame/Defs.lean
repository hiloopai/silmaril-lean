module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.MetaFrame.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Conc.MetaStar.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaFrame.lean
   Revision e12336bd2bf1086fc0c25a4b0fdf748215ba19a5. See docs/ssa/ssa-v2/krishnaswami-stage-ops.md. -/

@[expose] public section

namespace SSA.Lockset

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Specified.Ref (OpSpecs)

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : OpSpecs T} {Ax : CAx T}
  {Γ : Ctx S}
      {ξ : Comp Γ}

/-- What (S5) says of a judgement: it is derivable beside every frame, with the rules `R`. -/
def CJudg.FrameOK (Sg : OpSpecs T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) : CJudg T 𝓔 → Prop
  | .reg (Γ := Γ) μ L r P ε => ∀ F : CAssn T Γ, CDerOn Sg 𝓔 Ax R (.reg μ (L.star F) r (P.star F) ε)
  | .lab (Γ := Γ) μ L t M => ∀ F : CAssn T Γ, CDerOn Sg 𝓔 Ax R (.lab μ (L.star F) t (M.star F))
  | .eqReg (Γ := Γ) b L r r' P => ∀ F : CAssn T Γ,
      CDerOn Sg 𝓔 Ax R (.eqReg b (L.star F) r r' (P.star F))
  | .eqLab (Γ := Γ) b L t t' M => ∀ F : CAssn T Γ,
      CDerOn Sg 𝓔 Ax R (.eqLab b (L.star F) t t' (M.star F))

/-- What (S5) says of a judgement, in one form for the four. -/
theorem CJudg.FrameOK.apply {R : Bool → CRuleD16 → Prop} {j : CJudg T 𝓔} (h : CJudg.FrameOK Sg Ax R j)
    (F : CAssn T j.ctx) : CDerOn Sg 𝓔 Ax R (j.star F) := by
  cases j <;> exact h F

end Ref

end SSA.Lockset
