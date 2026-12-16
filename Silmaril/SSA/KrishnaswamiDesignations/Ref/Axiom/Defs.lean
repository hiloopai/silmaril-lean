module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Axiom.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Judge.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Subst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Axiom.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ Δ : Ctx S} {l : S.LTy}

/-- Substitution in a label type. -/
def LTyR.substS (L : LTyR I Γ l) (σ : Subst Γ Δ) : LTyR I Δ l :=
  L.map (I.substEnv σ) (I.substEnv_smul σ)

end Ref

end SSA.Designated
