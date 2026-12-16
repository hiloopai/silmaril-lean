module

public import Silmaril.SSA.FiniteConsequence.Elgot
public import Silmaril.SSA.FiniteConsequence.Evaluation
public import Silmaril.SSA.SameBaseConsequence.Models
public import Mathlib.Data.Set.Finite.Basic

/-! # An effect that observes finiteness of the set of possible arguments -/

@[expose] public section

namespace Silmaril.SSA.FiniteConsequence.Freeze

open _root_.SSA Silmaril.SSA.SameBaseConsequence.Orbit
open Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

universe u

/-- Any reply can occur, independently of the argument. The additional
effect records whether the set of arguments is finite. -/
def probe : Arrow Count.{u} (PUnit.{u+1} ⊕ Count.{u}) where
  ret _ := Set.univ
  small := Set.Finite
  empty := Set.finite_empty
  union _ _ := Set.finite_union

/-- Use zero and successor for the two pure primitives. -/
def witness : Categorical (Type u) signature := ⟨ideals, standard ideals probe⟩

/-- Both fields of the closed program's computation are observable. -/
def result (x : Argument) : Arrow PUnit.{u+1} PUnit.{u+1} := witness.interp.interp (program x)

end Silmaril.SSA.FiniteConsequence.Freeze
