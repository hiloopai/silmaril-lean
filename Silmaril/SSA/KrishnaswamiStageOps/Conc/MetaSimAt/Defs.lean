module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.MetaSimAt.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Conc.MetaRewrite.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Conc.MetaFrame.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaSimAt.lean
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
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

/-! ## (S5) for a second term -/

variable {𝓔 : CEffAlg T}

/-- What the theorem says of a judgement: a typing of a term gives, for a frame `F` and for a term
related to it where `F` has a state, the typing of that term beside `F`.  Nothing is said of an
equation. -/
def CJudg.SimAtOK (Sg : OpSpecs T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) : CJudg T 𝓔 → Prop
  | .reg (Γ := Γ) μ L r P ε => ∀ (F : CAssn T Γ) (ξ' : Comp Γ) (r' : CTm T Γ ξ' _ .reg),
      r.SimAt (fun γ : I.env Γ => (F.sat γ).Nonempty) r' →
      CDerOn Sg 𝓔 Ax R (.reg μ (L.star F) r' (P.star F) ε)
  | .lab (Γ := Γ) μ L t M => ∀ (F : CAssn T Γ) (ξ' : Comp Γ) (t' : CTm T Γ ξ' _ (.lab _)),
      t.SimAt (fun γ : I.env Γ => (F.sat γ).Nonempty) t' →
      CDerOn Sg 𝓔 Ax R (.lab μ (L.star F) t' (M.star F))
  | .eqReg _ _ _ _ _ => True
  | .eqLab _ _ _ _ _ => True

end Ref

end SSA.Lockset
