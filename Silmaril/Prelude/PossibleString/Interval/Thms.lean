module

public import Silmaril.Prelude.PossibleString.Interval.Defs
import Silmaril.Proofs.Prelude.PossibleString.Interval

@[expose] public section
namespace Silmaril.PossibleString.Interval

theorem mem_iff {x : Nat} {i : Interval} : x ∈ i ↔ i.lo ≤ x ∧ x < i.hi :=
  Silmaril.Proofs.Prelude.PossibleString.Interval.mem_iff

theorem mem_toSet {x : Nat} {i : Interval} : x ∈ i.toSet ↔ x ∈ i :=
  Silmaril.Proofs.Prelude.PossibleString.Interval.mem_toSet

theorem mem_toFinset {x : Nat} {i : Interval} : x ∈ i.toFinset ↔ x ∈ i :=
  Silmaril.Proofs.Prelude.PossibleString.Interval.mem_toFinset

theorem nonempty_iff {i : Interval} : i.Nonempty ↔ i.lo < i.hi :=
  Silmaril.Proofs.Prelude.PossibleString.Interval.nonempty_iff

theorem toFinset_eq_empty {i : Interval} : i.toFinset = ∅ ↔ ¬ i.Nonempty :=
  Silmaril.Proofs.Prelude.PossibleString.Interval.toFinset_eq_empty

theorem contains_refl (i : Interval) : i.Contains i :=
  Silmaril.Proofs.Prelude.PossibleString.Interval.contains_refl i

theorem contains_trans {a b c : Interval} (hab : a.Contains b) (hbc : b.Contains c) :
    a.Contains c := Silmaril.Proofs.Prelude.PossibleString.Interval.contains_trans hab hbc

theorem mem_of_contains {x : Nat} {outer inner : Interval}
    (h : outer.Contains inner) (hx : x ∈ inner) : x ∈ outer :=
  Silmaril.Proofs.Prelude.PossibleString.Interval.mem_of_contains h hx

theorem contains_iff_toFinset_subset {outer inner : Interval} (hi : inner.Nonempty) :
    outer.Contains inner ↔ inner.toFinset ⊆ outer.toFinset :=
  Silmaril.Proofs.Prelude.PossibleString.Interval.contains_iff_toFinset_subset hi

theorem splitAt_fst_union_snd (i : Interval) (cut : Nat) (h : i.lo ≤ cut ∧ cut ≤ i.hi) :
    i.toFinset = (splitAt i cut).1.toFinset ∪ (splitAt i cut).2.toFinset :=
  Silmaril.Proofs.Prelude.PossibleString.Interval.splitAt_fst_union_snd i cut h

theorem splitAt_mem_iff (i : Interval) (cut x : Nat) (h : i.lo ≤ cut ∧ cut ≤ i.hi) :
    x ∈ i ↔ x ∈ (splitAt i cut).1 ∨ x ∈ (splitAt i cut).2 :=
  Silmaril.Proofs.Prelude.PossibleString.Interval.splitAt_mem_iff i cut x h

theorem adjacent_disjoint {left right : Interval} (hleft : left.Nonempty)
    (hright : right.Nonempty) (h : Adjacent left right) :
    Disjoint left.toFinset right.toFinset :=
  Silmaril.Proofs.Prelude.PossibleString.Interval.adjacent_disjoint hleft hright h

theorem separated_disjoint {left right : Interval} (h : Separated left right) :
    Disjoint left.toFinset right.toFinset :=
  Silmaril.Proofs.Prelude.PossibleString.Interval.separated_disjoint h

theorem adjacent_union (left right : Interval) (hleft : left.Nonempty)
    (hright : right.Nonempty) (h : left.hi = right.lo) :
    left.toFinset ∪ right.toFinset = (⟨left.lo, right.hi⟩ : Interval).toFinset :=
  Silmaril.Proofs.Prelude.PossibleString.Interval.adjacent_union left right hleft hright h

theorem adjacent_union_rev (left right : Interval) (hleft : left.Nonempty)
    (hright : right.Nonempty) (h : right.hi = left.lo) :
    left.toFinset ∪ right.toFinset = (⟨right.lo, left.hi⟩ : Interval).toFinset :=
  Silmaril.Proofs.Prelude.PossibleString.Interval.adjacent_union_rev left right hleft hright h

theorem toAbsolute?_eq_some_iff {i : Interval} {span : Silmaril.Span.Absolute} :
    i.toAbsolute? = some span ↔ i.lo ≤ i.hi ∧ span.start = i.lo ∧ span.length = i.hi - i.lo :=
  Silmaril.Proofs.Prelude.PossibleString.Interval.toAbsolute?_eq_some_iff

end Silmaril.PossibleString.Interval
