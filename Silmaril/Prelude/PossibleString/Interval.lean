module

public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Sort
public import Init.Omega

/-! Generic half-open natural intervals and finite maximal runs.

The executable representation is an ordered pair of natural endpoints.  An interval denotes
`[lo, hi)`, so an interval with `hi ≤ lo` is empty.  Families of runs are represented as lists
in increasing coordinate order.  `maximalRuns` normalizes a finite support by sorting its
members and coalescing consecutive members.
-/

@[expose] public section

namespace Silmaril.PossibleString

structure Interval where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

namespace Interval

instance : Membership Nat Interval := ⟨fun i x => i.lo ≤ x ∧ x < i.hi⟩

instance (x : Nat) (i : Interval) : Decidable (x ∈ i) := inferInstanceAs (Decidable (i.lo ≤ x ∧ x < i.hi))

/-- Membership in the half-open interval `[lo, hi)`. -/
theorem mem_iff {x : Nat} {i : Interval} : x ∈ i ↔ i.lo ≤ x ∧ x < i.hi := Iff.rfl

/-- The interval has at least one point. -/
def Nonempty (i : Interval) : Prop := i.lo < i.hi

instance (i : Interval) : Decidable i.Nonempty := inferInstanceAs (Decidable (i.lo < i.hi))

/-- The finite set of natural points in an interval. -/
def toFinset (i : Interval) : Finset Nat := (Finset.range (i.hi - i.lo)).image (· + i.lo)

@[simp] theorem mem_toFinset {x : Nat} {i : Interval} : x ∈ i.toFinset ↔ x ∈ i := by
  constructor
  · intro hx
    rw [toFinset, Finset.mem_image] at hx
    rcases hx with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    have hle : i.lo ≤ i.hi := by omega
    constructor
    · omega
    · apply Nat.lt_sub_iff_add_lt.mp
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hk
  · intro hx
    rw [toFinset, Finset.mem_image]
    refine ⟨x - i.lo, ?_, ?_⟩
    · rw [Finset.mem_range]
      exact (Nat.sub_lt_sub_iff_right hx.1).2 hx.2
    · simpa [Nat.add_comm] using Nat.sub_add_cancel hx.1

@[simp] theorem nonempty_iff {i : Interval} : i.Nonempty ↔ i.lo < i.hi := Iff.rfl

@[simp] theorem toFinset_eq_empty {i : Interval} : i.toFinset = ∅ ↔ ¬ i.Nonempty := by
  constructor
  · intro h hi
    have hx : i.lo ∈ i.toFinset := mem_toFinset.mpr ⟨le_rfl, hi⟩
    rw [h] at hx
    simp at hx
  · intro h
    ext x
    rw [mem_toFinset]
    constructor
    · intro hx
      change i.lo ≤ x ∧ x < i.hi at hx
      exact False.elim (h (hx.1.trans_lt hx.2))
    · intro hx
      simp at hx

/-- Containment of half-open intervals. -/
def Contains (outer inner : Interval) : Prop := outer.lo ≤ inner.lo ∧ inner.hi ≤ outer.hi

@[simp] theorem contains_refl (i : Interval) : i.Contains i := ⟨le_rfl, le_rfl⟩

theorem contains_trans {a b c : Interval} (hab : a.Contains b) (hbc : b.Contains c) :
    a.Contains c := by
  exact ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩

theorem mem_of_contains {x : Nat} {outer inner : Interval}
    (h : outer.Contains inner) (hx : x ∈ inner) : x ∈ outer := by
  exact ⟨h.1.trans hx.1, lt_of_lt_of_le hx.2 h.2⟩

theorem contains_iff_toFinset_subset {outer inner : Interval} (hi : inner.Nonempty) :
    outer.Contains inner ↔ inner.toFinset ⊆ outer.toFinset := by
  constructor
  · intro h x hx
    exact mem_toFinset.mpr (mem_of_contains h (mem_toFinset.mp hx))
  · intro h
    have hlo : outer.lo ≤ inner.lo := by
      by_contra hn
      have hlt : outer.lo > inner.lo := Nat.lt_of_not_ge hn
      have hx : inner.lo ∈ inner.toFinset := by
        rw [mem_toFinset, mem_iff]
        exact ⟨le_rfl, hi⟩
      have := h hx
      rw [mem_toFinset, mem_iff] at this
      omega
    have hhi : inner.hi ≤ outer.hi := by
      by_contra hn
      have hlt : outer.hi < inner.hi := Nat.lt_of_not_ge hn
      have hx : inner.hi - 1 ∈ inner.toFinset := by
        rw [mem_toFinset, mem_iff]
        exact ⟨Nat.le_sub_one_of_lt hi, by omega⟩
      have := h hx
      rw [mem_toFinset, mem_iff] at this
      omega
    exact ⟨hlo, hhi⟩

/-- Split at a boundary. -/
def splitAt (i : Interval) (cut : Nat) : Interval × Interval :=
  (⟨i.lo, cut⟩, ⟨cut, i.hi⟩)

theorem splitAt_fst_union_snd (i : Interval) (cut : Nat) (h : i.lo ≤ cut ∧ cut ≤ i.hi) :
    i.toFinset = (splitAt i cut).1.toFinset ∪ (splitAt i cut).2.toFinset := by
  ext x
  simp only [splitAt, Finset.mem_union, mem_toFinset]
  change (i.lo ≤ x ∧ x < i.hi) ↔
    (i.lo ≤ x ∧ x < cut) ∨ (cut ≤ x ∧ x < i.hi)
  omega

theorem splitAt_mem_iff (i : Interval) (cut x : Nat) (h : i.lo ≤ cut ∧ cut ≤ i.hi) :
    x ∈ i ↔ x ∈ (splitAt i cut).1 ∨ x ∈ (splitAt i cut).2 := by
  rw [← mem_toFinset, splitAt_fst_union_snd i cut h]
  simp [mem_toFinset]

/-- Adjacent intervals share a boundary and have no overlapping point. -/
def Adjacent (left right : Interval) : Prop := left.hi = right.lo ∨ right.hi = left.lo

/-- Two intervals are separated by a strict gap. -/
def Separated (left right : Interval) : Prop := left.hi < right.lo ∨ right.hi < left.lo

theorem adjacent_disjoint {left right : Interval} (_hleft : left.Nonempty)
    (_hright : right.Nonempty) (h : Adjacent left right) :
    Disjoint left.toFinset right.toFinset := by
  rw [Finset.disjoint_left]
  intro x hx hy
  have hx' := mem_toFinset.mp hx
  have hy' := mem_toFinset.mp hy
  change left.lo ≤ x ∧ x < left.hi at hx'
  change right.lo ≤ x ∧ x < right.hi at hy'
  rcases h with h | h <;> omega

theorem separated_disjoint {left right : Interval} (h : Separated left right) :
    Disjoint left.toFinset right.toFinset := by
  rw [Finset.disjoint_left]
  intro x hx hy
  have hx' := mem_toFinset.mp hx
  have hy' := mem_toFinset.mp hy
  change left.lo ≤ x ∧ x < left.hi at hx'
  change right.lo ≤ x ∧ x < right.hi at hy'
  rcases h with h | h <;> omega

theorem adjacent_union (left right : Interval) (_hleft : left.Nonempty)
    (_hright : right.Nonempty) (h : left.hi = right.lo) :
    left.toFinset ∪ right.toFinset =
      (⟨left.lo, right.hi⟩ : Interval).toFinset := by
  ext x
  simp only [Finset.mem_union, mem_toFinset]
  change (left.lo ≤ x ∧ x < left.hi) ∨ (right.lo ≤ x ∧ x < right.hi) ↔
    left.lo ≤ x ∧ x < right.hi
  simp [Nonempty] at _hleft _hright
  omega

theorem adjacent_union_rev (left right : Interval) (_hleft : left.Nonempty)
    (_hright : right.Nonempty) (h : right.hi = left.lo) :
    left.toFinset ∪ right.toFinset =
      (⟨right.lo, left.hi⟩ : Interval).toFinset := by
  rw [Finset.union_comm]
  exact adjacent_union right left _hright _hleft h

theorem separated_union (left right : Interval) (h : Separated left right) :
    Disjoint left.toFinset right.toFinset := separated_disjoint h

end Interval


end Silmaril.PossibleString
