module

public import Silmaril.Prelude.PossibleString.Interval.Defs
import Silmaril.Prelude.Span.Thms
import Mathlib.Order.Interval.Set.Defs
import Init.Omega

/-! Proofs for `Silmaril.Prelude.PossibleString.Interval.Thms`. -/

public section

namespace Silmaril.Proofs.Prelude.PossibleString.Interval

open Silmaril.PossibleString Silmaril.PossibleString.Interval

theorem toSet_eq_empty_iff {i : Interval} : i.toSet = ∅ ↔ ¬ i.Nonempty := by
  constructor
  · intro h hi
    have hx : i.lo ∈ i.toSet := show i.lo ≤ i.lo ∧ i.lo < i.hi from ⟨le_rfl, hi⟩
    rw [h] at hx
    exact hx
  · intro h
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    exact h (lt_of_le_of_lt hx.1 hx.2)

theorem toFinset_eq_empty_iff {i : Interval} : i.toFinset = ∅ ↔ ¬ i.Nonempty := by
  rw [toFinset, Finset.Ico_eq_empty_iff, Interval.Nonempty]

theorem contains_iff_toSet_subset {outer inner : Interval} (hi : inner.Nonempty) :
    outer.Contains inner ↔ inner.toSet ⊆ outer.toSet := by
  constructor
  · intro h x hx
    exact ⟨h.1.trans hx.1, lt_of_lt_of_le hx.2 h.2⟩
  · intro h
    have hlo : inner.lo ∈ outer := h (show inner.lo ≤ inner.lo ∧ inner.lo < inner.hi from
      ⟨le_rfl, hi⟩)
    have hhi : inner.hi - 1 ∈ outer := h (show inner.lo ≤ inner.hi - 1 ∧ inner.hi - 1 < inner.hi by
      change inner.lo < inner.hi at hi
      omega)
    change outer.lo ≤ inner.lo ∧ inner.lo < outer.hi at hlo
    change outer.lo ≤ inner.hi - 1 ∧ inner.hi - 1 < outer.hi at hhi
    change inner.lo < inner.hi at hi
    exact ⟨hlo.1, by omega⟩

theorem splitAt_mem_iff (i : Interval) (cut x : Nat) (h : i.lo ≤ cut ∧ cut ≤ i.hi) :
    x ∈ i ↔ x ∈ (i.splitAt cut).1 ∨ x ∈ (i.splitAt cut).2 := by
  change (i.lo ≤ x ∧ x < i.hi) ↔ (i.lo ≤ x ∧ x < cut) ∨ (cut ≤ x ∧ x < i.hi)
  omega

theorem splitAt_fst_union_snd (i : Interval) (cut : Nat) (h : i.lo ≤ cut ∧ cut ≤ i.hi) :
    i.toFinset = (i.splitAt cut).1.toFinset ∪ (i.splitAt cut).2.toFinset := by
  ext x
  simp only [toFinset, Finset.mem_union, Finset.mem_Ico]
  exact splitAt_mem_iff i cut x h

theorem disjoint_of_hi_le_lo {left right : Interval} (h : left.hi ≤ right.lo) :
    Disjoint left.toFinset right.toFinset := by
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [toFinset, Finset.mem_Ico] at hx hy
  omega

theorem adjacent_disjoint {left right : Interval} (h : left.Adjacent right) :
    Disjoint left.toFinset right.toFinset := by
  rcases h with h | h
  · exact disjoint_of_hi_le_lo h.le
  · exact (disjoint_of_hi_le_lo h.le).symm

theorem separated_disjoint {left right : Interval} (h : left.Separated right) :
    Disjoint left.toFinset right.toFinset := by
  rcases h with h | h
  · exact disjoint_of_hi_le_lo h.le
  · exact (disjoint_of_hi_le_lo h.le).symm

theorem adjacent_union (left right : Interval) (hleft : left.lo ≤ left.hi)
    (hright : right.lo ≤ right.hi) (h : left.hi = right.lo) :
    left.toFinset ∪ right.toFinset = (⟨left.lo, right.hi⟩ : Interval).toFinset := by
  ext x
  simp only [toFinset, Finset.mem_union, Finset.mem_Ico]
  omega

theorem toAbsolute?_ofAbsolute (span : Span.Absolute) :
    (ofAbsolute span).toAbsolute? = some span :=
  Span.Absolute.ofBounds_eq_some_iff.mpr ⟨rfl, rfl⟩

theorem toAbsolute?_eq_none_iff {i : Interval} : i.toAbsolute? = none ↔ i.hi < i.lo :=
  Span.Absolute.ofBounds_eq_none_iff

theorem ofAbsolute_of_toAbsolute?_eq_some {i : Interval} {span : Span.Absolute}
    (h : i.toAbsolute? = some span) : ofAbsolute span = i := by
  obtain ⟨start, stop⟩ := Span.Absolute.ofBounds_eq_some_iff.mp h
  cases i
  simp only [ofAbsolute, start, stop]

end Silmaril.Proofs.Prelude.PossibleString.Interval
