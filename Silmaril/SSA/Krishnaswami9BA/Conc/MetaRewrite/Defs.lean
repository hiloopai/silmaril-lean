module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaRewrite.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.TermSim.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaSubst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaRewrite.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I}

variable {𝓔 : CEffAlg9BA T}

/-- What the theorem says of a judgement: a typing of a term is a typing of every term related
to it.  Nothing is said of an equation. -/
def CJudg9BA.SimOK (Sg : SpecsD16 I) (Ax : CAx9BA T) (R : Bool → CRuleD16 → Prop) : CJudg9BA T 𝓔 → Prop
  | .reg μ L r P ε => ∀ r', r.Sim r' → CDerOn9BA Sg 𝓔 Ax R (.reg μ L r' P ε)
  | .lab μ L t M => ∀ t', t.Sim t' → CDerOn9BA Sg 𝓔 Ax R (.lab μ L t' M)
  | .eqReg _ _ _ _ _ => True
  | .eqLab _ _ _ _ _ => True

end Ref

end SSA
