module

public import Silmaril.SSA.KrishnaswamiSyntax.Ref.Term.Defs
import Silmaril.Proofs.SSA.KrishnaswamiSyntax.Ref.Term

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Term.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

universe u

namespace SSA.Interpreted

open _root_.SSA.Ref

open Nom

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

namespace RTm

variable {I : Model 𝔸 S W}

/-- (M0): the denotation is equivariant in the environment. -/
theorem den_smul (π : FinPerm 𝔸) : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (t : RTm I♭ Γ l P) →
    (γ : I.env Γ) → SemRel I π l P (t.den γ) (t.den (π • γ)) :=
  @proof_den_smul 𝔸 _ _ S W _ I π

end RTm

end Ref

end SSA.Interpreted
