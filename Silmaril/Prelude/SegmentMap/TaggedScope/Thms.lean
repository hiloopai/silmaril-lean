module

public import Silmaril.Prelude.SegmentMap.TaggedScope.Defs
public import Silmaril.Prelude.PossibleString.Footprint.Interval.Thms
public import Silmaril.Prelude.PossibleString.Interval.Thms

@[expose] public section

namespace Silmaril.SegmentMap

open Silmaril.PossibleString

universe u

variable {Tag : Type u}

namespace TaggedScope

theorem union_mem_iff {footprints : List Footprint} {address : Nat} :
    address ∈ union footprints ↔ ∃ footprint ∈ footprints, address ∈ footprint := by
  induction footprints with
  | nil => simp [union]
  | cons footprint footprints ih =>
      simp [union, ih]

theorem scope_mem_iff {table : TaggedScope Tag} {address : Nat} :
    address ∈ table.scope ↔ ∃ leaf ∈ table.leaves, address ∈ leaf.scope := by
  rw [scope, union_mem_iff]
  simp

theorem disjoint_of_mem_of_ne {leaves : List (Leaf Tag)}
    (hpair : leaves.Pairwise (fun left right => Disjoint left.scope right.scope))
    {left right : Leaf Tag} (hleft : left ∈ leaves) (hright : right ∈ leaves)
    (hne : left ≠ right) :
    Disjoint left.scope right.scope := by
  induction leaves generalizing left right with
  | nil => exact nomatch hleft
  | cons first rest ih =>
      rw [List.pairwise_cons] at hpair
      simp only [List.mem_cons] at hleft hright
      rcases hleft with rfl | hleft
      · rcases hright with rfl | hright
        · exact False.elim (hne rfl)
        · exact hpair.1 _ hright
      · rcases hright with rfl | hright
        · exact Disjoint.symm (hpair.1 _ hleft)
        · exact ih hpair.2 hleft hright hne

theorem scan_eq_some_iff {leaves : List (Leaf Tag)}
    (hdisjoint : leaves.Pairwise (fun left right => Disjoint left.scope right.scope))
    {address : Nat} {leaf : Leaf Tag} :
    scan address leaves = some leaf ↔ leaf ∈ leaves ∧ leaf.covers address := by
  induction leaves generalizing leaf with
  | nil => simp [scan]
  | cons first rest ih =>
      rw [List.pairwise_cons] at hdisjoint
      by_cases hfirst : first.covers address
      · constructor
        · intro h
          simp [scan, hfirst] at h
          cases h
          exact ⟨by simp, hfirst⟩
        · rintro ⟨hmem, hcover⟩
          rcases (List.mem_cons.mp hmem) with heq | hrestmem
          · cases heq
            simp [scan, hfirst]
          · have hdis := hdisjoint.1 _ hrestmem
            exact False.elim ((Footprint.disjoint_iff_forall_mem.mp hdis) address
              (by simpa [Leaf.scope, Leaf.covers, Interval.ofAbsolute] using hfirst)
              (by simpa [Leaf.scope, Leaf.covers, Interval.ofAbsolute] using hcover))
      · constructor
        · intro h
          simp [scan, hfirst] at h
          have hrest := (ih hdisjoint.2).mp h
          exact ⟨by simp [hrest.1], hrest.2⟩
        · rintro ⟨hmem, hcover⟩
          rcases (List.mem_cons.mp hmem) with heq | hrestmem
          · cases heq
            exact False.elim (hfirst hcover)
          · simpa [scan, hfirst] using (ih hdisjoint.2).mpr ⟨hrestmem, hcover⟩

theorem lookup_eq_some_iff {table : TaggedScope Tag} {address : Nat} {leaf : Leaf Tag} :
    table.lookup address = some leaf ↔
      leaf ∈ table.leaves ∧ leaf.covers address :=
  scan_eq_some_iff table.disjoint

theorem lookup_eq_none_iff {table : TaggedScope Tag} {address : Nat} :
    table.lookup address = none ↔ ∀ leaf ∈ table.leaves, ¬ leaf.covers address := by
  constructor
  · intro h leaf hmem hcover
    have hsome := (scan_eq_some_iff table.disjoint).mpr ⟨hmem, hcover⟩
    change scan address table.leaves = none at h
    rw [h] at hsome
    cases hsome
  · intro h
    cases hscan : scan address table.leaves with
    | none => exact hscan
    | some leaf =>
        have hcover := (scan_eq_some_iff table.disjoint).mp hscan
        exact False.elim (h leaf hcover.1 hcover.2)

theorem unique_covering_owner {table : TaggedScope Tag} {address : Nat}
    {left right : Leaf Tag} (hleft : left ∈ table.leaves) (hright : right ∈ table.leaves)
    (left_cover : left.covers address) (right_cover : right.covers address) :
    left = right := by
  by_contra hne
  have hdisjoint : Disjoint left.scope right.scope :=
    disjoint_of_mem_of_ne table.disjoint hleft hright hne
  exact (Footprint.disjoint_iff_forall_mem.mp hdisjoint)
    address (by simpa [Leaf.scope, Leaf.covers, Interval.ofAbsolute] using left_cover)
    (by simpa [Leaf.scope, Leaf.covers, Interval.ofAbsolute] using right_cover)

theorem scope_mem_iff_exists_cover {table : TaggedScope Tag} {address : Nat} :
    address ∈ table.scope ↔ ∃ leaf ∈ table.leaves, leaf.covers address := by
  rw [scope_mem_iff]
  simp [Leaf.scope, Leaf.covers, Interval.ofAbsolute]

/-! ## Executable and proved fixtures -/

def leftLeaf : Leaf Nat := ⟨10, ⟨8, 2⟩, by decide⟩
def middleLeaf : Leaf Nat := ⟨20, ⟨0, 5⟩, by decide⟩
def rightLeaf : Leaf Nat := ⟨30, ⟨5, 2⟩, by decide⟩

def fixture : TaggedScope Nat :=
  { leaves := [leftLeaf, rightLeaf, middleLeaf]
    disjoint := List.Pairwise.cons
      (by
        intro leaf hleaf
        simp at hleaf
        rcases hleaf with rfl | rfl
        · simpa [leftLeaf, rightLeaf, Leaf.scope, Interval.ofAbsolute, Span.Absolute.stop] using
            Footprint.disjoint_ofInterval_of_separated (i := ⟨8, 10⟩) (j := ⟨5, 7⟩)
              (Or.inr (by decide))
        · simpa [leftLeaf, middleLeaf, Leaf.scope, Interval.ofAbsolute, Span.Absolute.stop] using
            Footprint.disjoint_ofInterval_of_separated (i := ⟨8, 10⟩) (j := ⟨0, 5⟩)
              (Or.inr (by decide)))
      (by
        rw [List.pairwise_cons]
        constructor
        · intro leaf hleaf
          simp at hleaf
          rcases hleaf with rfl
          simpa [rightLeaf, middleLeaf, Leaf.scope, Interval.ofAbsolute, Span.Absolute.stop] using
            Footprint.disjoint_ofInterval_of_adjacent (i := ⟨5, 7⟩) (j := ⟨0, 5⟩)
              (Or.inr rfl)
        · simp) }

example : fixture.lookup 1 = some middleLeaf := by
  simp [fixture, TaggedScope.lookup, scan, leftLeaf, rightLeaf, middleLeaf,
    Leaf.covers, Span.Absolute.stop]
example : fixture.lookup 6 = some rightLeaf := by
  simp [fixture, TaggedScope.lookup, scan, leftLeaf, rightLeaf, middleLeaf,
    Leaf.covers, Span.Absolute.stop]
example : fixture.lookup 5 = some rightLeaf := by
  simp [fixture, TaggedScope.lookup, scan, leftLeaf, rightLeaf, middleLeaf,
    Leaf.covers, Span.Absolute.stop]
example : ¬ middleLeaf.covers 5 := by decide
example : fixture.lookup 7 = none := by
  simp [fixture, TaggedScope.lookup, scan, leftLeaf, rightLeaf, middleLeaf,
    Leaf.covers, Span.Absolute.stop]
example : fixture.lookup 8 = some leftLeaf := by
  simp [fixture, TaggedScope.lookup, scan, leftLeaf, rightLeaf, middleLeaf,
    Leaf.covers, Span.Absolute.stop]
example : fixture.lookup 10 = none := by
  simp [fixture, TaggedScope.lookup, scan, leftLeaf, rightLeaf, middleLeaf,
    Leaf.covers, Span.Absolute.stop]

end TaggedScope

end Silmaril.SegmentMap
