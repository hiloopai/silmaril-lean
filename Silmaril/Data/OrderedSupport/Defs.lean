module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.RelClasses

/-!
# Strictly ordered finite supports

`OrderedSupport α lt` is a list representation of a finite support whose entries
are strictly increasing for the relation `lt`.  The invariant is stored as
`List.Pairwise lt`; when `lt` is irreflexive this already implies `Nodup`, so
conversion to a `Finset` can reuse the list directly instead of deduplicating it
again.

For a `LinearOrder`, `ofFinset` uses Mathlib's `Finset.sort` (merge sort) and
stores the resulting strictly increasing list.  For callers with an explicitly
chosen executable strict total order, `ofFinsetBy` and `ofListBy` use
`linearOrderOfSTO` locally and expose the list with respect to the original
strict relation.

The round-trip and extensionality theorems are in
`Silmaril.Data.OrderedSupport.Thms`.
-/

@[expose] public section

universe u

namespace Silmaril.Data

/-- A finite support represented by a list strictly increasing for `lt`.

The representation does not store a separate `Nodup` proof: for every
irreflexive `lt`, `List.Pairwise lt` implies `List.Nodup`. -/
def OrderedSupport (α : Type u) (lt : α → α → Prop) : Type u :=
  { xs : List α // xs.Pairwise lt }

namespace OrderedSupport

variable {α : Type u} {lt : α → α → Prop}

/-- The canonical list backing the support. -/
def toList (s : OrderedSupport α lt) : List α := s.1

/-- The strict ordering invariant. -/
theorem pairwise (s : OrderedSupport α lt) : s.toList.Pairwise lt := s.2

/-- The number of entries in the support. -/
def length (s : OrderedSupport α lt) : Nat := s.toList.length

/-- Membership in the backing list. -/
def Mem (s : OrderedSupport α lt) (a : α) : Prop := a ∈ s.toList

instance : Membership α (OrderedSupport α lt) := ⟨Mem⟩

@[simp] theorem mem_def {a : α} {s : OrderedSupport α lt} : a ∈ s ↔ a ∈ s.toList := Iff.rfl

/-- The empty support. -/
def empty (α : Type u) (lt : α → α → Prop) : OrderedSupport α lt := ⟨[], .nil⟩

/-- A singleton support. -/
def singleton (a : α) : OrderedSupport α lt := ⟨[a], .cons (by simp) .nil⟩

/-- Get the entry at a valid rank. -/
def get (s : OrderedSupport α lt) (i : Fin s.length) : α :=
  s.toList.get ⟨i.1, i.2⟩

/-- The rank of an entry, if present.  This is a linear scan of the backing list. -/
def rank? [BEq α] [LawfulBEq α] (s : OrderedSupport α lt) (a : α) : Option (Fin s.length) :=
  if h : s.toList.idxOf a < s.length then some ⟨s.toList.idxOf a, h⟩ else none

/-- Strictly increasing lists are duplicate-free for irreflexive relations. -/
theorem nodup [Std.Irrefl lt] (s : OrderedSupport α lt) : s.toList.Nodup :=
  s.pairwise.nodup

/-- Convert to a `Finset` by reusing the backing list and its derived `Nodup`
proof.  This route performs no sorting and no deduplication. -/
def toFinset [Std.Irrefl lt] (s : OrderedSupport α lt) : Finset α :=
  ⟨s.toList, s.nodup⟩

section LinearOrder

variable [LinearOrder α]

/-- The sorted support of a finset, using Mathlib's `Finset.sort` (merge sort). -/
def ofFinset (s : Finset α) : OrderedSupport α (· < ·) :=
  ⟨s.sort (· ≤ ·), by simpa [List.sortedLT_iff_pairwise] using Finset.sortedLT_sort s⟩

/-- Canonicalize declaration-order input by deduplicating through `Finset` and
then sorting. -/
def ofList (xs : List α) : OrderedSupport α (· < ·) :=
  ofFinset xs.toFinset

end LinearOrder

/-- The sorted support of a finset for an explicitly supplied strict total
order.  The local `LinearOrder` is built only to reuse `Finset.sort`; the stored
invariant is still `List.Pairwise lt`. -/
def ofFinsetBy (lt : α → α → Prop) [DecidableRel lt] [IsStrictTotalOrder α lt]
    (s : Finset α) : OrderedSupport α lt :=
  letI : LinearOrder α := linearOrderOfSTO lt
  ⟨s.sort (· ≤ ·), by
    change List.Pairwise (@LT.lt α (linearOrderOfSTO lt).toLT) (s.sort (· ≤ ·))
    simpa [List.sortedLT_iff_pairwise] using (Finset.sortedLT_sort s)⟩

/-- Canonicalize declaration-order input for an explicitly supplied strict total
order by deduplicating through `Finset` and then sorting. -/
def ofListBy (lt : α → α → Prop) [DecidableRel lt] [IsStrictTotalOrder α lt]
    (xs : List α) : OrderedSupport α lt :=
  letI : LinearOrder α := linearOrderOfSTO lt
  ofFinsetBy lt xs.toFinset

end OrderedSupport

end Silmaril.Data
