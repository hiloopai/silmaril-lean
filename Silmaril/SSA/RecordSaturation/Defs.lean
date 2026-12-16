module

public import Silmaril.SSA.AssertionCompleteness.Targets.Defs

/-!
# Closing entry assertions under frames

New results for Neel Krishnaswami's original sequential rules.
See the [source guide](README.md).
-/

@[expose] public section

namespace SSA.RecordSaturation

open Ref
open Silmaril.SSA.AssertionCompleteness.Pointers (unrestricted)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {l k : S.LTy}

/-- Every exit accepts every state. Use identity grades in the simulation square. -/
abbrev exits (I : Model N S W) (Γ : Ctx S) (l : S.LTy) := (unrestricted I Γ l).set .one

/-- Include every extension by an arbitrary disjoint frame, leaf by leaf. -/
abbrev close (M : LTyR I Γ k) := M.star .top

/-- An entry domain is upward closed in the separation algebra. -/
def Upward (M : LTyR I Γ k) : Prop :=
  ∀ γ x a b w, a ∈ M.at γ x → SepAlg.Join a b w → w ∈ M.at γ x

end SSA.RecordSaturation
