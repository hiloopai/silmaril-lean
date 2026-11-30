module

public import Silmaril.Logic.Halting.Defs

/-! # A catalogue of halting evidence

A format grades the finite witnesses of its designated computation in its own units.
Rows retain their typed problems and checked evidence. Edges compare the designated
computations at two rows, with optional maps of bounds in the proved directions.
-/

@[expose] public section

namespace Silmaril.Logic.Halting.Catalogue

universe i u v

/-- An operational reading of one format and the cost of its witnesses. -/
structure Format where
  Problem : Type u
  computation : Computation.{u, v} Problem
  cost : (p : Problem) → computation.Witness p → Nat

/-- Interpret another problem carrier using the same computation and cost after decoding. -/
def Format.reduct {Q : Type u} (F : Format.{u, v}) (decode : Q → F.Problem) : Format.{u, v} where
  Problem := Q
  computation := F.computation.reduct decode
  cost p := F.cost (decode p)

/-- The type of a problem depends on its format. -/
structure Point {Index : Type i} (F : Index → Format.{u, v}) where
  format : Index
  problem : (F format).Problem

variable {Index : Type i} {F : Index → Format.{u, v}}

/-- Halting in the designated computation at this point. -/
def Point.Halts (p : Point F) : Prop :=
  (F p.format).computation.Halts p.problem

/-- A successful witness with a certified upper bound in the format's cost units. -/
structure BoundedWitness (p : Point F) (bound : Nat) where
  witness : (F p.format).computation.Witness p.problem
  accepts : (F p.format).computation.accepts p.problem witness
  within : (F p.format).cost p.problem witness ≤ bound

/-- Some accepted witness has cost at most the given bound. -/
def Point.HaltsWithin (p : Point F) (bound : Nat) : Prop :=
  Nonempty (BoundedWitness p bound)

/-- A checked absence of accepted witnesses at one bound. -/
structure BoundedMiss (p : Point F) where
  bound : Nat
  noWitness : ¬ p.HaltsWithin bound

/-- Unknown permits a bounded miss and makes no claim about unbounded halting. -/
inductive Verdict (p : Point F)
  | haltedWithin (bound : Nat) (evidence : BoundedWitness p bound)
  | nonhalting (evidence : ¬ p.Halts)
  | unknown (miss : Option (BoundedMiss p))

/-- Halting preservation between two fixed computations. -/
def Point.Implies (p q : Point F) : Prop := p.Halts → q.Halts

/-- Halting preservation and reflection between two fixed computations. -/
def Point.Equivalent (p q : Point F) : Prop := p.Halts ↔ q.Halts

/-- A directed translation of checked upper bounds. -/
structure BoundMap (p q : Point F) where
  translate : Nat → Nat
  sound : ∀ n, p.HaltsWithin n → q.HaltsWithin (translate n)

/-- The two points have the same bounded verdict at every budget. -/
def Point.SameBounds (p q : Point F) : Prop :=
  ∀ n, p.HaltsWithin n ↔ q.HaltsWithin n

/-- An operational edge and its available quantitative evidence. -/
inductive Edge (p q : Point F)
  | implication (proof : p.Implies q) (bound : Option (BoundMap p q))
  | equivalence (proof : p.Equivalent q)
      (forwardBound : Option (BoundMap p q)) (backwardBound : Option (BoundMap q p))

/-- A named catalogue entry with evidence indexed by its own problem. -/
structure Row (F : Index → Format.{u, v}) where
  name : String
  point : Point F
  verdict : Verdict point

/-- An edge whose endpoints are actual rows in this table. -/
structure Link (rows : Array (Row F)) where
  name : String
  source : Fin rows.size
  target : Fin rows.size
  edge : Edge rows[source].point rows[target].point

structure Table (F : Index → Format.{u, v}) where
  rows : Array (Row F)
  links : List (Link rows)

end Silmaril.Logic.Halting.Catalogue
