module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.MetaRewrite.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaSubst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaRewrite.lean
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
  {I : Interpretation 𝔸 𝒟 W}

variable {T : ThrModel I 𝒩}

variable {𝓔 : CEffAlg T}

/-- What the theorem says of a judgement: a typing of a term is a typing of every term related
to it.  Nothing is said of an equation. -/
def CJudg.SimOK (Sg : OpSpecs T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) : CJudg T 𝓔 → Prop
  | .reg μ L r P ε => ∀ r', r.Sim r' → CDerOn Sg 𝓔 Ax R (.reg μ L r' P ε)
  | .lab μ L t M => ∀ t', t.Sim t' → CDerOn Sg 𝓔 Ax R (.lab μ L t' M)
  | .eqReg _ _ _ _ _ => True
  | .eqLab _ _ _ _ _ => True

end Ref

end SSA.RunOrder
