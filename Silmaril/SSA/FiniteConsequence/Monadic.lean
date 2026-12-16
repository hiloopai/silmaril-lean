module

public import Silmaril.SSA.FiniteConsequence.Evaluation
import Silmaril.Proofs.SSA.FiniteConsequence.Simulation

/-! # Monadic validity of the conditional rewrite -/

public section

namespace Silmaril.SSA.FiniteConsequence.Freeze

open _root_.SSA Silmaril.SSA.SameBaseConsequence.Orbit
open Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

universe u
variable {K : IndexedElgotFreyd.{u} (Type u)} (I : Interp signature K)

/-- Equality of the calls on the entire countable orbit suffices in
any categorical background. This uses pure simulation uniformity. -/
theorem rewrite_of_along
    (h : K.reidx (along I) (I.interp (call current)) = K.reidx (along I) (I.interp (call initial))) :
    (categorical (Type u)).Sat ⟨K, I⟩ rewrite :=
  Silmaril.Proofs.SSA.FiniteConsequence.rewrite_of_along I h

/-- Reindexing a represented computation is precomposition of
functions. Ordinary induction along the orbit now applies. -/
theorem along_of_invariant (r : Representation K.toIndexedFreyd)
    (h : (categorical (Type u)).Sat ⟨K, I⟩ invariant) :
    K.reidx (along I) (I.interp (call current)) = K.reidx (along I) (I.interp (call initial)) :=
  Silmaril.Proofs.SSA.FiniteConsequence.along_of_invariant I r h

theorem monadic_entails : (monadic (Type u)).Entails {invariant} rewrite :=
  fun M h => rewrite_of_along M.interp (along_of_invariant M.interp
    (ofMonad M.bg.down.toStrongMonad) (h invariant rfl))

end Silmaril.SSA.FiniteConsequence.Freeze
