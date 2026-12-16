module

public import Silmaril.SSA.SameBaseConsequence.Monadic
public import Silmaril.SSA.SameBaseConsequence.Models
import Silmaril.Proofs.SSA.SameBaseConsequence.Exit

/-! # A closed equation separating the two consequence relations on Set -/

public section

namespace Silmaril.SSA.SameBaseConsequence.Orbit

open Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

universe u

/-- Coordinate k satisfies all tests except the kth one. -/
theorem coordinate_test (k n : ℕ) :
    (categorical (Type u)).Sat (coordinate k) (test n) ↔ n ≠ k :=
  Silmaril.Proofs.SSA.SameBaseConsequence.coordinate_test k n

theorem coordinate_fails (k : ℕ) : ¬ (categorical (Type u)).Sat (coordinate k) conclusion :=
  Silmaril.Proofs.SSA.SameBaseConsequence.coordinate_fails k

theorem moving_test (n : ℕ) : (categorical (Type u)).Sat movingExit (test n) :=
  Silmaril.Proofs.SSA.SameBaseConsequence.moving_test n

theorem moving_fails : ¬ (categorical (Type u)).Sat movingExit conclusion :=
  Silmaril.Proofs.SSA.SameBaseConsequence.moving_fails

theorem categorical_not_entails : ¬ (categorical (Type u)).Entails premises conclusion :=
  fun h => moving_fails (h movingExit (fun _ ⟨n, hn⟩ => hn ▸ moving_test n))

/-- A strict difference of semantic consequence, on one base, at one
finite signature, using only closed native equations. -/
theorem separation :
    (monadic (Type u)).Entails premises conclusion ∧
      ¬ (categorical (Type u)).Entails premises conclusion :=
  ⟨monadic_entails, categorical_not_entails⟩

/-- The new model fails to be representable for an observable reason. -/
theorem moving_not_representable : ¬ Representable movingExit.{u}.bg.toIndexedFreyd :=
  fun h => moving_fails (sat_of_along movingExit.interp (along_of_tests movingExit.interp h.choose moving_test))

end Silmaril.SSA.SameBaseConsequence.Orbit
