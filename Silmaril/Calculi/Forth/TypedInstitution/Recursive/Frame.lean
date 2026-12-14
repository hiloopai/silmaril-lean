module

public import Silmaril.Calculi.Forth.TypedInstitution.Recursive.Observed
import Silmaril.Proofs.Calculi.Forth.TypedInstitution.Recursive.Frame

/-! Possible-outcome equations and refinements survive framing, even for
recursive code and non-injective observations of effects. -/

public section
namespace Silmaril.Calculi.Forth.TypedInstitution.Recursive

open Elgot
open Typed (Shape Stack)

variable {T : Type} {m : Type → Type} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
  (φ : ForspElgot.IterHom m SetM) {X : Signature T} (M : Model X (sig (T := T) (m := m)))
  {i o : Shape T} (a b : Arrow .general X i o)

theorem possible_le_iff :
    M.Sat (categorical (possible φ)) ⟨i, o, .le a b⟩ ↔
      ∀ x w, outputs φ M a x w ⊆ outputs φ M b x w :=
  Proofs.Calculi.Forth.TypedInstitution.Recursive.possible_le_iff φ M a b

theorem possible_frame_le (s : Shape T) (h : M.Sat (categorical (possible φ)) ⟨i, o, .le a b⟩) :
    M.Sat (categorical (possible φ)) ⟨_, _, .le (a.frame s) (b.frame s)⟩ :=
  Proofs.Calculi.Forth.TypedInstitution.Recursive.possible_frame_le φ M a b s h

theorem possible_frame_eq (s : Shape T) (h : M.Sat (categorical (possible φ)) ⟨i, o, .eq a b⟩) :
    M.Sat (categorical (possible φ)) ⟨_, _, .eq (a.frame s) (b.frame s)⟩ :=
  Set.Subset.antisymm (possible_frame_le φ M a b s h.subset) (possible_frame_le φ M b a s h.superset)

variable {s : Shape T} (tail : Stack M.target.sig.spec s)

include tail in
/-- An inhabitant of the suffix shape witnesses the converse. -/
theorem frame_le_iff : M.Sat (categorical (possible φ)) ⟨_, _, .le (a.frame s) (b.frame s)⟩ ↔
    M.Sat (categorical (possible φ)) ⟨i, o, .le a b⟩ :=
  ⟨Proofs.Calculi.Forth.TypedInstitution.Recursive.reflect_frame_le φ M a b tail,
    possible_frame_le φ M a b s⟩

include tail in
theorem frame_eq_iff : M.Sat (categorical (possible φ)) ⟨_, _, .eq (a.frame s) (b.frame s)⟩ ↔
    M.Sat (categorical (possible φ)) ⟨i, o, .eq a b⟩ :=
  ⟨fun h => Set.Subset.antisymm ((frame_le_iff φ M a b tail).mp h.subset)
    ((frame_le_iff φ M b a tail).mp h.superset), possible_frame_eq φ M a b s⟩

end Silmaril.Calculi.Forth.TypedInstitution.Recursive
