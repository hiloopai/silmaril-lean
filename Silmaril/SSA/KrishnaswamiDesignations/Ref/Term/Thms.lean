module

public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Term.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Ref.Term

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Term.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

universe u

namespace SSA.Designated

open _root_.SSA.Ref

open Nom

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]

namespace RTm

variable {I : Model 𝔸 𝒟 W}

/-- (M0): the denotation is equivariant in the environment. -/
theorem den_smul (π : FinPerm 𝔸) : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (t : RTm I♭ Γ l P) →
    (γ : I.env Γ) → SemRel I π l P (t.den γ) (t.den (π • γ)) :=
  @proof_den_smul 𝔸 _ _ S 𝒟 W _ I π

end RTm

end Ref

end SSA.Designated
