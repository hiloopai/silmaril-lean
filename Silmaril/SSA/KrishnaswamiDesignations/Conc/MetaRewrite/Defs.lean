module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaRewrite.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaSubst.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.TermSim.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaRewrite.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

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
def CJudg.SimOK (Sg : Specs I) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) : CJudg T 𝓔 → Prop
  | .reg μ L r P ε => ∀ r', r.Sim r' → CDerOn Sg 𝓔 Ax R (.reg μ L r' P ε)
  | .lab μ L t M => ∀ t', t.Sim t' → CDerOn Sg 𝓔 Ax R (.lab μ L t' M)
  | .eqReg _ _ _ _ _ => True
  | .eqLab _ _ _ _ _ => True

end Ref

end SSA.Designated
