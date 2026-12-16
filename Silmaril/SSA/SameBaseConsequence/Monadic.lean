module

public import Silmaril.SSA.SameBaseConsequence.Enumeration
import Silmaril.Proofs.SSA.SameBaseConsequence.Orbit

/-! # Why the loop equation follows in every strong Elgot monad on Set -/

public section

namespace Silmaril.SSA.SameBaseConsequence.Orbit

open _root_.SSA Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

universe u
variable {K : IndexedElgotFreyd.{u} (Type u)} (I : Interp signature K)

/-- Uniformity applies to an equality of whole computations on the
external orbit. No representability assumption is needed here. -/
theorem sat_of_along
    (h : K.reidx (along I) (I.interp step) = K.reidx (along I) (K.pure (I.interpP advance))) :
    (categorical (Type u)).Sat ⟨K, I⟩ conclusion :=
  Silmaril.Proofs.SSA.SameBaseConsequence.sat_of_along I h

/-- In a representation, the pulled-back computations are functions
out of the countable object. Each test gives equality at one input. -/
theorem along_of_tests (r : Representation K.toIndexedFreyd)
    (h : ∀ n, (categorical (Type u)).Sat ⟨K, I⟩ (test n)) :
    K.reidx (along I) (I.interp step) = K.reidx (along I) (K.pure (I.interpP advance)) :=
  Silmaril.Proofs.SSA.SameBaseConsequence.along_of_tests I r h

/-- The sort, both pure instructions, the effectful step and the
strong Elgot monad are all universally quantified. -/
theorem monadic_entails : (monadic (Type u)).Entails premises conclusion :=
  fun M h => sat_of_along M.interp (along_of_tests M.interp (ofMonad M.bg.down.toStrongMonad)
    (fun n => h (test n) ⟨n, rfl⟩))

end Silmaril.SSA.SameBaseConsequence.Orbit
