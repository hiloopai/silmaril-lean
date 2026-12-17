module

public import Silmaril.SSA.KrishnaswamiLift.Generic.MetaBetaLab.Thms
public import Silmaril.SSA.KrishnaswamiLift.Generic.Embed.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.MetaCong.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaCong.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaCong.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.V2cf150ea.Ref

open Designated Designated.Ref Nom SepAlg
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Specified.Ref (OpSpecs)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

variable {𝓔 : CEffAlg T}

variable {𝒪 : OpSpecs T} {Ax : CAx T}

/-- **The equation follows the typing**, for a relation on terms and a mode `ν`.  For a typing of
`r` at `P` in a mode that `ν` is below, and `Rel r r'`: the equation `r = r' : P`, and a typing
of `r'` at `P`, in the mode `ν`, with the same rules, at an effect with every predicate of that of
`r`.  For a label term, at the same type. -/
def CJudg.Follows (𝒪 : OpSpecs T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) (b : Bool) (ν : Mode)
    (Rel : CTmRel T) :
    CJudg T 𝓔 → Prop
  | .reg μ L r P ε => Mode.Below ν μ → ∀ r', Rel _ _ _ _ r r' → CDer 𝒪 𝓔 Ax (.eqReg b L r r' P) ∧
      ∃ ε' : 𝓔.E _, CDerOn 𝒪 𝓔 Ax R (.reg ν L r' P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε)
  | .lab μ L t M => Mode.Below ν μ → ∀ t', Rel _ _ _ _ t t' → CDer 𝒪 𝓔 Ax (.eqLab b L t t' M) ∧
      CDerOn 𝒪 𝓔 Ax R (.lab ν L t' M)
  | _ => True

end SSA.V2cf150ea.Ref
