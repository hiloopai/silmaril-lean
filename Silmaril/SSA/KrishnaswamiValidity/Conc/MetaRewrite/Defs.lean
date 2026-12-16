module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaRewrite.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaSubst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaRewrite.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I}

variable {𝓔 : Graded.CEffAlg T}

/-- What the theorem says of a judgement: a typing of a term is a typing of every term related
to it.  Nothing is said of an equation. -/
def Graded.CJudg.SimOK (Sg : SpecsD16 I) (Ax : CAx9BA T) (R : Bool → CRuleD16 → Prop) : Graded.CJudg T 𝓔 → Prop
  | .reg μ L r P ε => ∀ r', r.Sim r' → Graded.CDerOn Sg 𝓔 Ax R (.reg μ L r' P ε)
  | .lab μ L t M => ∀ t', t.Sim t' → Graded.CDerOn Sg 𝓔 Ax R (.lab μ L t' M)
  | .eqReg _ _ _ _ _ => True
  | .eqLab _ _ _ _ _ => True

end Ref

end SSA
