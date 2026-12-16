module

import Silmaril.SSA.SameBaseConsequence.Thms

/-! # Clients of the public same-base comparison -/

namespace Silmaril.SSA.SameBaseConsequence.Tests

open CategoryTheory Silmaril.SSA.CalculusInstitution Freyd.KleisliImage Orbit

-- Native, closed loop equation at one and the same signature in Set.
example : conclusion.equation.judgment = ([], .unit) := rfl

example :
    (((Freyd.iter .imp).monadicIsos Type).room signature).Entails premises conclusion ∧
      ¬ (((Freyd.iter.{0,0,1} .imp).categoricalIsos Type).room signature).Entails premises conclusion :=
  separation

-- The first coordinate exits immediately. Later ones continue at zero.
example : ¬ (Orbit.categorical Type).Sat (coordinate 0) (test 0) :=
  fun e => (coordinate_test 0 0).mp e rfl

example : (Orbit.categorical Type).Sat (coordinate 7) (test 0) :=
  (coordinate_test 7 0).mpr (by decide)

example : ¬ (Orbit.monadic Type).Entails (premises \ {test 7}) conclusion :=
  omitted_test (fun _ h => h.1) (k := 7) (fun h => h.2 rfl)

-- Every individual test holds, but the whole orbit distinguishes the bodies.
example :
    let I := movingExit.{0}.interp
    let K := movingExit.{0}.bg
    (∀ n, (Orbit.categorical Type).Sat movingExit (test n)) ∧
      K.reidx (along I) (I.interp step) ≠ K.reidx (along I) (K.pure (I.interpP advance)) :=
  ⟨moving_test, fun h => moving_fails (sat_of_along movingExit.interp h)⟩

-- The same model distinguishes the checked flat programs.
example : ¬ ((Freyd.program.categoricalIsos Type).room signature).Sat movingExit
    (conclusion.translate toProgram.equation) :=
  fun h => moving_fails ((sat_program movingExit conclusion).mp h)

-- The pure fragment agrees even at the separating signature.
example (Γ : Set (Sentence (direct .pure) signature)) (p : Sentence (direct .pure) signature) :
    (((Freyd.iter .pure).monadicIsos Type).room signature).Entails Γ p ↔
      ((Freyd.pure.{0,0,1}.categoricalIsos Type).room signature).Entails Γ p :=
  (grade_entails_iff Γ p).trans (grade_value_entails_iff Γ p)

end Silmaril.SSA.SameBaseConsequence.Tests
