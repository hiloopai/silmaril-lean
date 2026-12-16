module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Axiom.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Ref.Judge.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Ref.Subst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Axiom.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 S W} {Γ Δ : Ctx S} {l : S.LTy}

/-- Substitution in a label type. -/
def LTyR.substS (L : LTyR I Γ l) (σ : Subst Γ Δ) : LTyR I Δ l :=
  L.map (I.substEnv σ) (I.substEnv_smul σ)

end Ref

end SSA.Interpreted
