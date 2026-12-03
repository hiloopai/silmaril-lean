module

public import Silmaril.Prelude.PossibleString.Interval.Defs
public import Mathlib.Order.Interval.Set.Defs
import Silmaril.Proofs.Prelude.PossibleString.Interval

/-!
# Half-open natural intervals: theorems

Membership is decided from the endpoints (`mem_mk`, `mem_toSet` and `mem_toFinset` are `simp`
lemmas). The structural relations `Contains`, `Adjacent` and `Separated` are related to point
sets here; longer proofs are in `Silmaril.Proofs.Prelude.PossibleString.Interval`.
-/

public section

namespace Silmaril.PossibleString.Interval



/-! ## Membership and point sets -/

theorem mem_iff {x : Nat} {i : Interval} : x ∈ i ↔ i.lo ≤ x ∧ x < i.hi := Iff.rfl

@[simp] theorem mem_mk {x lo hi : Nat} : x ∈ (⟨lo, hi⟩ : Interval) ↔ lo ≤ x ∧ x < hi := Iff.rfl

@[simp] theorem mem_toSet {x : Nat} {i : Interval} : x ∈ i.toSet ↔ x ∈ i := Iff.rfl

theorem toSet_eq_Ico (i : Interval) : i.toSet = Set.Ico i.lo i.hi := rfl

@[simp] theorem mem_toFinset {x : Nat} {i : Interval} : x ∈ i.toFinset ↔ x ∈ i :=
  Finset.mem_Ico

@[simp] theorem coe_toFinset (i : Interval) : (i.toFinset : Set Nat) = i.toSet :=
  Finset.coe_Ico i.lo i.hi

@[simp] theorem card_toFinset (i : Interval) : i.toFinset.card = i.length := Nat.card_Ico _ _

theorem nonempty_iff {i : Interval} : i.Nonempty ↔ i.lo < i.hi := Iff.rfl

theorem nonempty_iff_exists_mem {i : Interval} : i.Nonempty ↔ ∃ x, x ∈ i :=
  ⟨fun h => ⟨i.lo, le_rfl, h⟩, fun ⟨_, hx⟩ => lt_of_le_of_lt hx.1 hx.2⟩

theorem nonempty_iff_length_pos {i : Interval} : i.Nonempty ↔ 0 < i.length :=
  Nat.sub_pos_iff_lt.symm

theorem toSet_eq_empty_iff {i : Interval} : i.toSet = ∅ ↔ ¬ i.Nonempty :=
  Proofs.Prelude.PossibleString.Interval.toSet_eq_empty_iff

theorem toFinset_eq_empty {i : Interval} : i.toFinset = ∅ ↔ ¬ i.Nonempty :=
  Proofs.Prelude.PossibleString.Interval.toFinset_eq_empty_iff

/-! ## Structural containment -/

@[simp] theorem contains_refl (i : Interval) : i.Contains i := ⟨le_rfl, le_rfl⟩

theorem contains_trans {a b c : Interval} (hab : a.Contains b) (hbc : b.Contains c) :
    a.Contains c := ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩

theorem mem_of_contains {x : Nat} {outer inner : Interval}
    (h : outer.Contains inner) (hx : x ∈ inner) : x ∈ outer :=
  ⟨h.1.trans hx.1, lt_of_lt_of_le hx.2 h.2⟩

theorem toSet_subset_of_contains {outer inner : Interval} (h : outer.Contains inner) :
    inner.toSet ⊆ outer.toSet := fun _ => mem_of_contains h

/-- For a nonempty inner interval, structural containment is inclusion of points. -/
theorem contains_iff_toSet_subset {outer inner : Interval} (hi : inner.Nonempty) :
    outer.Contains inner ↔ inner.toSet ⊆ outer.toSet :=
  Proofs.Prelude.PossibleString.Interval.contains_iff_toSet_subset hi

theorem contains_iff_toFinset_subset {outer inner : Interval} (hi : inner.Nonempty) :
    outer.Contains inner ↔ inner.toFinset ⊆ outer.toFinset := by
  rw [contains_iff_toSet_subset hi, ← Finset.coe_subset, coe_toFinset, coe_toFinset]

/-! ## Splitting -/

theorem splitAt_mem_iff (i : Interval) (cut x : Nat) (h : i.lo ≤ cut ∧ cut ≤ i.hi) :
    x ∈ i ↔ x ∈ (i.splitAt cut).1 ∨ x ∈ (i.splitAt cut).2 :=
  Proofs.Prelude.PossibleString.Interval.splitAt_mem_iff i cut x h

theorem splitAt_fst_union_snd (i : Interval) (cut : Nat) (h : i.lo ≤ cut ∧ cut ≤ i.hi) :
    i.toFinset = (i.splitAt cut).1.toFinset ∪ (i.splitAt cut).2.toFinset :=
  Proofs.Prelude.PossibleString.Interval.splitAt_fst_union_snd i cut h

/-! ## Adjacency and separation -/

theorem Adjacent.symm {left right : Interval} (h : left.Adjacent right) : right.Adjacent left :=
  Or.symm h

theorem Separated.symm {left right : Interval} (h : left.Separated right) :
    right.Separated left := Or.symm h

/-- Adjacent intervals share no point, whether or not they are empty or reversed. -/
theorem adjacent_disjoint {left right : Interval} (h : left.Adjacent right) :
    Disjoint left.toFinset right.toFinset :=
  Proofs.Prelude.PossibleString.Interval.adjacent_disjoint h

theorem separated_disjoint {left right : Interval} (h : left.Separated right) :
    Disjoint left.toFinset right.toFinset :=
  Proofs.Prelude.PossibleString.Interval.separated_disjoint h

/-- Two non-reversed intervals that meet at `left.hi = right.lo` cover exactly
`[left.lo, right.hi)`. -/
theorem adjacent_union (left right : Interval) (hleft : left.lo ≤ left.hi)
    (hright : right.lo ≤ right.hi) (h : left.hi = right.lo) :
    left.toFinset ∪ right.toFinset = (⟨left.lo, right.hi⟩ : Interval).toFinset :=
  Proofs.Prelude.PossibleString.Interval.adjacent_union left right hleft hright h

theorem adjacent_union_rev (left right : Interval) (hleft : left.lo ≤ left.hi)
    (hright : right.lo ≤ right.hi) (h : right.hi = left.lo) :
    left.toFinset ∪ right.toFinset = (⟨right.lo, left.hi⟩ : Interval).toFinset := by
  rw [Finset.union_comm]
  exact adjacent_union right left hright hleft h

/-! ## Absolute spans -/

@[simp] theorem mem_ofAbsolute {x : Nat} {span : Span.Absolute} :
    x ∈ ofAbsolute span ↔ span.start ≤ x ∧ x < span.stop := Iff.rfl

@[simp] theorem length_ofAbsolute (span : Span.Absolute) :
    (ofAbsolute span).length = span.length :=
  Nat.add_sub_cancel_left _ _

theorem contains_ofAbsolute_iff {parent child : Span.Absolute} :
    (ofAbsolute parent).Contains (ofAbsolute child) ↔ child.Within parent := Iff.rfl

@[simp] theorem toAbsolute?_ofAbsolute (span : Span.Absolute) :
    (ofAbsolute span).toAbsolute? = some span :=
  Proofs.Prelude.PossibleString.Interval.toAbsolute?_ofAbsolute span

theorem toAbsolute?_eq_none_iff {i : Interval} : i.toAbsolute? = none ↔ i.hi < i.lo :=
  Proofs.Prelude.PossibleString.Interval.toAbsolute?_eq_none_iff

theorem ofAbsolute_of_toAbsolute?_eq_some {i : Interval} {span : Span.Absolute}
    (h : i.toAbsolute? = some span) : ofAbsolute span = i :=
  Proofs.Prelude.PossibleString.Interval.ofAbsolute_of_toAbsolute?_eq_some h

end Silmaril.PossibleString.Interval
