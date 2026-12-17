module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.MetaSimAt.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaRewrite.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaFrame.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaSimAt.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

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

end SSA.RunOrder
