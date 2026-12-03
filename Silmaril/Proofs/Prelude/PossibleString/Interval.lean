module

public import Silmaril.Prelude.PossibleString.Interval.Defs

public section

namespace Silmaril.Proofs.Prelude.PossibleString.Interval

open Silmaril.PossibleString

 theorem mem_iff {x : Nat} {i : Interval} : x ∈ i ↔ i.lo ≤ x ∧ x < i.hi := Iff.rfl

theorem mem_toSet {x : Nat} {i : Interval} : x ∈ i.toSet ↔ x ∈ i := Iff.rfl

theorem mem_toFinset {x : Nat} {i : Interval} : x ∈ i.toFinset ↔ x ∈ i := by
  constructor
  · intro hx
    rw [Interval.toFinset, Finset.mem_image] at hx
    rcases hx with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    have hle : i.lo ≤ i.hi := by omega
    constructor
    · omega
    · exact Nat.lt_sub_iff_add_lt.mp (by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hk)
  · intro hx
    rw [Interval.toFinset, Finset.mem_image]
    refine ⟨x - i.lo, ?_, ?_⟩
    · rw [Finset.mem_range]
      exact (Nat.sub_lt_sub_iff_right hx.1).2 hx.2
    · simpa [Nat.add_comm] using Nat.sub_add_cancel hx.1

theorem nonempty_iff {i : Interval} : i.Nonempty ↔ i.lo < i.hi := Iff.rfl

theorem toFinset_eq_empty {i : Interval} : i.toFinset = ∅ ↔ ¬ i.Nonempty := by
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

theorem contains_refl (i : Interval) : i.Contains i := ⟨le_rfl, le_rfl⟩

theorem contains_trans {a b c : Interval} (hab : a.Contains b) (hbc : b.Contains c) :
    a.Contains c := ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩

theorem mem_of_contains {x : Nat} {outer inner : Interval}
    (h : outer.Contains inner) (hx : x ∈ inner) : x ∈ outer :=
  ⟨h.1.trans hx.1, lt_of_lt_of_le hx.2 h.2⟩

theorem contains_iff_toFinset_subset {outer inner : Interval} (hi : inner.Nonempty) :
    outer.Contains inner ↔ inner.toFinset ⊆ outer.toFinset := by
  constructor
  · intro h x hx
    exact mem_toFinset.mpr (mem_of_contains h (mem_toFinset.mp hx))
  · intro h
    have hlo : outer.lo ≤ inner.lo := by
      by_contra hn
      have hx : inner.lo ∈ inner.toFinset := mem_toFinset.mpr ⟨le_rfl, hi⟩
      have hx' := h hx
      rw [mem_toFinset] at hx'
      change outer.lo ≤ inner.lo ∧ inner.lo < outer.hi at hx'
      omega
    have hhi : inner.hi ≤ outer.hi := by
      by_contra hn
      have hx : inner.hi - 1 ∈ inner.toFinset := by
        rw [mem_toFinset]
        exact ⟨Nat.le_sub_one_of_lt hi, by omega⟩
      have hx' := h hx
      rw [mem_toFinset] at hx'
      change outer.lo ≤ inner.hi - 1 ∧ inner.hi - 1 < outer.hi at hx'
      omega
    exact ⟨hlo, hhi⟩

theorem splitAt_fst_union_snd (i : Interval) (cut : Nat) (h : i.lo ≤ cut ∧ cut ≤ i.hi) :
    i.toFinset = (Interval.splitAt i cut).1.toFinset ∪ (Interval.splitAt i cut).2.toFinset := by
  ext x
  simp only [Interval.splitAt, Finset.mem_union, mem_toFinset]
  change (i.lo ≤ x ∧ x < i.hi) ↔
    (i.lo ≤ x ∧ x < cut) ∨ (cut ≤ x ∧ x < i.hi)
  omega

theorem splitAt_mem_iff (i : Interval) (cut x : Nat) (h : i.lo ≤ cut ∧ cut ≤ i.hi) :
    x ∈ i ↔ x ∈ (Interval.splitAt i cut).1 ∨ x ∈ (Interval.splitAt i cut).2 := by
  rw [← mem_toFinset, splitAt_fst_union_snd i cut h]
  simp [mem_toFinset]

theorem adjacent_disjoint {left right : Interval} (_hleft : left.Nonempty)
    (_hright : right.Nonempty) (h : Interval.Adjacent left right) :
    Disjoint left.toFinset right.toFinset := by
  rw [Finset.disjoint_left]
  intro x hx hy
  have hx' := mem_toFinset.mp hx
  have hy' := mem_toFinset.mp hy
  change left.lo ≤ x ∧ x < left.hi at hx'
  change right.lo ≤ x ∧ x < right.hi at hy'
  rcases h with h | h <;> omega

theorem separated_disjoint {left right : Interval} (h : Interval.Separated left right) :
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
    left.toFinset ∪ right.toFinset = (⟨left.lo, right.hi⟩ : Interval).toFinset := by
  ext x
  simp only [Finset.mem_union, mem_toFinset]
  change (left.lo ≤ x ∧ x < left.hi) ∨ (right.lo ≤ x ∧ x < right.hi) ↔
    left.lo ≤ x ∧ x < right.hi
  simp [Interval.Nonempty] at _hleft _hright
  omega

theorem adjacent_union_rev (left right : Interval) (_hleft : left.Nonempty)
    (_hright : right.Nonempty) (h : right.hi = left.lo) :
    left.toFinset ∪ right.toFinset = (⟨right.lo, left.hi⟩ : Interval).toFinset := by
  rw [Finset.union_comm]
  exact adjacent_union right left _hright _hleft h

theorem toAbsolute?_eq_some_iff {i : Interval} {span : Silmaril.Span.Absolute} :
    i.toAbsolute? = some span ↔ i.lo ≤ i.hi ∧ span.start = i.lo ∧ span.length = i.hi - i.lo := by
  cases span
  by_cases h : i.lo ≤ i.hi <;> simp [Interval.toAbsolute?, h, eq_comm]

end Silmaril.Proofs.Prelude.PossibleString.Interval
