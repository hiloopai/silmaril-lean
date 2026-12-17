module

public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms

/-!
# Restricting a unit-valued refill

A new interpretation of Neel Krishnaswami's concurrent SSA, using the
[original standard heap](../../../../NOTICES/KrishnaswamiSSA).
-/

@[expose] public section

namespace SSA.HavocResponse

variable {𝔸 : Type} [DecidableEq 𝔸]

/-- Two cells. Uses below require different addresses. -/
def twoCells (x y : 𝔸) (v w : Val 𝔸) : Heap 𝔸 :=
  (Heap.single x v).union (Heap.single y w)

/-- Every allocated cell contains the numeral zero. -/
def Zeroed (p : Heap 𝔸) : Prop :=
  ∀ x v, p.val x = some v → v = .num 0

/-- A full row and column of two-cell heaps force ownership of both
addresses even in a larger precise predicate. -/
def Rows (S : Set (Heap 𝔸)) (x y : 𝔸) : Prop :=
  x ≠ y ∧ ∀ v, twoCells x y (.num 1) v ∈ S ∧ twoCells y x (.num 1) v ∈ S

/-- The predicate has a zeroed member and requires two fixed keys.
The row and column are witnesses that this requirement persists. -/
def Selectable (S : Set (Heap 𝔸)) : Prop :=
  (∃ p ∈ S, Zeroed p) ∧ ∃ x y, Rows S x y ∧ ∀ p ∈ S, x ∈ p.dom ∧ y ∈ p.dom

/-- Restrict selectable predicates to zeroed members. -/
def select (S : Set (Heap 𝔸)) : Set (Heap 𝔸) :=
  {p | p ∈ S ∧ (Selectable S → Zeroed p)}

end SSA.HavocResponse
