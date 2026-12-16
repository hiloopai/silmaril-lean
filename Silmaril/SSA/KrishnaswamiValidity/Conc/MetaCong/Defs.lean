module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaCong.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.Embed.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaBetaLab.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaCong.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

variable {𝓔 : Graded.CEffAlg T}

variable {Sg : SpecsD16 I} {Ax : CAx9BA T}

/-- **The equation followsGraded the typing**, for a relation on terms and a mode `ν`.  For a typing of
`r` at `P` in a mode that `ν` is below, and `Rel r r'`: the equation `r = r' : P`, and a typing
of `r'` at `P`, in the mode `ν`, with the same rules, at an effect with every predicate of that of
`r`.  For a label term, at the same type. -/
def Graded.CJudg.Follows (Sg : SpecsD16 I) (Ax : CAx9BA T) (R : Bool → CRuleD16 → Prop) (b : Bool) (ν : Mode)
    (Rel : CTmRel9BA T) :
    Graded.CJudg T 𝓔 → Prop
  | .reg μ L r P ε => Mode.Below ν μ → ∀ r', Rel _ _ _ _ r r' → Graded.CDer Sg 𝓔 Ax (.eqReg b L r r' P) ∧
      ∃ ε' : 𝓔.E _, Graded.CDerOn Sg 𝓔 Ax R (.reg ν L r' P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε)
  | .lab μ L t M => Mode.Below ν μ → ∀ t', Rel _ _ _ _ t t' → Graded.CDer Sg 𝓔 Ax (.eqLab b L t t' M) ∧
      Graded.CDerOn Sg 𝓔 Ax R (.lab ν L t' M)
  | _ => True

end Ref

end SSA
