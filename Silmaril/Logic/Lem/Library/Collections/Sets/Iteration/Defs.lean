module

public import Mathlib.Data.Set.Card
public import Silmaril.Semantics.Domain.Parameterized.Iteration.Thms

/-! # Bounded Set iteration, finite successful runs and the least closed extension -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Sets.Iteration

open Semantics.Domain
variable {α : Type} (f : Set α → Set α)

/-- Add all consequences, retaining even elements that the transformer discards. -/
def step (s : Set α) : Set α := f s ∪ s

/-- Finite iteration. Stability makes further steps redundant. -/
def bounded (n : Nat) (s : Set α) : Set α := (step f)^[n] s

open Classical in
/-- Return at the subset test or continue on the enlarged set. -/
noncomputable def next (s : Set α) : Part (Set α ⊕ Set α) :=
  Part.some (if f s ⊆ s then .inl s else .inr (step f s))

/-- Successful finite evaluations of the unbounded tail call. -/
noncomputable def unbounded : Set α → Part (Set α) := Elgot.iter (next f)

/-- The parameter is the initial set. -/
def body (F : Set α →o Set α) : Set α × Set α →o Set α where
  toFun z := F z.2 ∪ z.1
  monotone' _ _ h := Set.union_subset_union (F.monotone h.2) h.1

/-- The mathematical closure need not be reached in finitely many calls. -/
noncomputable def least (F : Set α →o Set α) : Set α →o Set α := Parameterized.lfp (body F)

open Classical in
/-- A total solution may choose any single fallback for divergent runs. -/
noncomputable def complete (d : Set α) (x : Set α) : Set α :=
  if h : (unbounded f x).Dom then (unbounded f x).get h else d

end Silmaril.Logic.Lem.Library.Collections.Sets.Iteration
