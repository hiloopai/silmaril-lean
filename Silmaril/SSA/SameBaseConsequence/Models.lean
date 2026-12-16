module

public import Silmaril.SSA.SameBaseConsequence.Enumeration
public import Silmaril.SSA.SameBaseConsequence.ReducedPower
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # A moving exit in Krishnaswami's relational semantics -/

@[expose] public section

namespace Silmaril.SSA.SameBaseConsequence.Orbit

open CategoryTheory _root_.SSA _root_.SSA.TypeModel Filter
open Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage (Categorical)

universe u

/-- Exit at the named state k and take one successor step everywhere else. -/
def exitAt (k : ℕ) (a : Count.{u}) : PUnit.{u+1} ⊕ Count.{u} :=
  if a.down = k then .inl .unit else .inr ⟨a.down + 1⟩

/-- Interpret the pure instructions by zero and successor. The step
can be any computation with this profile. -/
def standard (K : IndexedElgotFreyd.{u} (Type u)) (g : K.Hom Count (PUnit.{u+1} ⊕ Count.{u})) :
    Interp signature K where
  base _ := Count
  pop
    | .start => ↾fun _ => ⟨0⟩
    | .next => ↾fun a => ⟨a.down + 1⟩
  eop _ := g

def coordinate (k : ℕ) : Categorical (Type u) signature :=
  ⟨rel, standard rel (Rel.pure (exitAt k))⟩

/-- The quotient is by eventual equality of *whole* relations.
For each k the kth loop exits after k continuations. -/
def movingExit : Categorical (Type u) signature :=
  let K := reducedPower (atTop : Filter ℕ) rel
  ⟨K, standard K (Germ.ofFun fun k => Rel.pure (exitAt k))⟩

end Silmaril.SSA.SameBaseConsequence.Orbit
