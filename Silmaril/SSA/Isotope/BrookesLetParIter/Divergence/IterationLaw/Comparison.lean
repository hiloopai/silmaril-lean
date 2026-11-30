module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Defs

/-! # Store-uniform step and return comparisons for iteration laws -/

@[expose] public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw

open Silmaril.Semantics.Brookes.Divergence

variable {B X Y : Type}

/-- A comparison with at most one silent step of right-hand preparation.
Left steps match the exact label, including visible store-preserving
edges. Right steps either match the exact label or are silent and
strictly decrease the rank. The same clauses apply at every store. -/
structure Comparison (p : Machine Store X B) (q : Machine Store Y B) where
  rel : X → Y → Nat → Prop
  leftStep : ∀ {x y n label x'}, rel x y n → p.Steps x label x' →
    ∃ middle y' n', (middle = y ∨ q.Steps y .silent middle) ∧
      q.Steps middle label y' ∧ rel x' y' n'
  rightStep : ∀ {x y n label y'}, rel x y n → q.Steps y label y' →
    (∃ x' n', p.Steps x label x' ∧ rel x' y' n') ∨
      (label = .silent ∧ ∃ n' < n, rel x y' n')
  leftReturn : ∀ {x y n b}, rel x y n → p.inspect x = .inl b →
    ∃ y', (y' = y ∨ q.Steps y .silent y') ∧ q.inspect y' = .inl b
  rightReturn : ∀ {x y n b}, rel x y n → q.inspect y = .inl b → p.inspect x = .inl b

/-- The entries are related by a store-uniform iteration-law comparison. -/
def Comparison.At {p : Machine Store X B} {q : Machine Store Y B} (x : X) (y : Y) : Prop :=
  ∃ c : Comparison p q, c.rel x y 0

/-- A comparison between typed lowerings at their entries. -/
def Compares (left right : Lowered B) : Prop :=
  Comparison.At (p := left.machine) (q := right.machine) left.entry right.entry

end Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw
