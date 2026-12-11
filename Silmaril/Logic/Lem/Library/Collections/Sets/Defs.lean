module

public import Silmaril.Logic.Lem.Library.Collections.Map.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.List.Sort
public import Mathlib.Logic.Relation

/-! # Characteristic sets, finite enumerations and relations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Sets

variable {α β : Type}

def elements (p : α → Bool) : Set α := {x | p x}

noncomputable def char (s : Set α) (x : α) : Bool :=
  @decide (x ∈ s) (Classical.propDecidable _)

def insert [DecidableEq α] (x : α) (p : α → Bool) : α → Bool := fun y => decide (y = x) || p y

def fromList [DecidableEq α] (xs : List α) : α → Bool := fun x => decide (x ∈ xs)

def Enumerates (s : Set α) (xs : List α) : Prop := xs.Nodup ∧ ∀ x, x ∈ xs ↔ x ∈ s

noncomputable def enumerate {s : Set α} (h : s.Finite) : List α := h.toFinset.toList

/-- Set_helpers.fold has an order-independent result on commuting actions. -/
def Folds (f : α → β → β) (s : Set α) (z y : β) : Prop :=
  ∃ xs, Enumerates s xs ∧ xs.foldr f z = y

noncomputable def ordered {s : Set α} (h : s.Finite) (le : α → α → Bool) : List α :=
  (enumerate h).mergeSort le

noncomputable def choose {s : Set α} (h : s.Nonempty) : α := h.choose

/-- Three disjoint cases, including infinite sets in the final branch. -/
noncomputable def cases (s : Set α) (e : β) (single : α → β) (many : β) : β := by
  classical
  exact if s = ∅ then e else if h : ∃ x, s = {x} then single h.choose else many

def edges (s : Set (α × β)) (x : α) (y : β) : Prop := (x, y) ∈ s

/-- Positive paths. No reflexive edges are added by convention. -/
def closure (s : Set (α × α)) : Set (α × α) := {p | Relation.TransGen (edges s) p.1 p.2}

end Silmaril.Logic.Lem.Library.Collections.Sets
