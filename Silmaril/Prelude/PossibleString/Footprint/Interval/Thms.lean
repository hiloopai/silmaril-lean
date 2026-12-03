module

public import Silmaril.Prelude.PossibleString.Footprint.Interval.Defs
public import Silmaril.Prelude.PossibleString.Footprint.Thms
public import Silmaril.Prelude.PossibleString.Interval.Thms
import Silmaril.Proofs.Prelude.PossibleString.FootprintInterval

/-!
# Footprints of half-open intervals: theorems

`ofInterval` sends `Interval` membership, structural containment, adjacency,
separation and splitting to the footprint lattice. Intersections of intervals are
intervals (`ofInterval_inf`), which is how windows are clipped. Bounds are interval
inclusions (`boundedBy_iff_le_ofInterval`), and the finite set of an interval
footprint is `Interval.toFinset`.
-/

public section

namespace Silmaril.PossibleString.Footprint

open Silmaril.Proofs.Prelude.PossibleString.FootprintInterval

variable {i j : Interval} {x n : Nat}

@[simp] theorem mem_ofInterval : x ∈ ofInterval i ↔ x ∈ i := Iff.rfl

theorem cells_ofInterval (i : Interval) : (ofInterval i).cells = i.toSet := rfl

@[simp] theorem ofFinset_toFinset_interval (i : Interval) : ofFinset i.toFinset = ofInterval i :=
  cells_injective i.coe_toFinset

@[simp] theorem finite_ofInterval (i : Interval) : (ofInterval i).Finite :=
  ofFinset_toFinset_interval i ▸ finite_ofFinset i.toFinset

@[simp] theorem toFinset_ofInterval (i : Interval) :
    (ofInterval i).toFinset (finite_ofInterval i) = i.toFinset :=
  ofFinset_injective (by simp)

theorem ofInterval_eq_bot_iff : ofInterval i = ⊥ ↔ ¬ i.Nonempty := by
  rw [← cells_inj, cells_ofInterval, cells_bot, Interval.toSet_eq_empty_iff]

theorem ofInterval_ne_bot_iff : ofInterval i ≠ ⊥ ↔ i.Nonempty := by
  rw [Ne, ofInterval_eq_bot_iff, not_not]

/-- A zero-length interval has no points, wherever it starts. -/
@[simp] theorem ofInterval_self (n : Nat) : ofInterval ⟨n, n⟩ = ⊥ :=
  ofInterval_eq_bot_iff.2 (lt_irrefl n)

theorem single_eq_ofInterval (x : Nat) : single x = ofInterval ⟨x, x + 1⟩ := by
  ext y; simp; omega

theorem ofInterval_le_of_contains (h : i.Contains j) : ofInterval j ≤ ofInterval i :=
  Interval.toSet_subset_of_contains h

/-- For a nonempty inner interval, footprint inclusion is structural containment. -/
theorem ofInterval_le_iff_contains (hj : j.Nonempty) : ofInterval j ≤ ofInterval i ↔ i.Contains j :=
  (Interval.contains_iff_toSet_subset hj).symm

/-- Intersecting intervals is clipping their endpoints. -/
theorem ofInterval_inf (i j : Interval) :
    ofInterval i ⊓ ofInterval j = ofInterval ⟨max i.lo j.lo, min i.hi j.hi⟩ := by
  ext x; simp [Interval.mem_iff]; omega

theorem disjoint_ofInterval_of_adjacent (h : i.Adjacent j) : Disjoint (ofInterval i) (ofInterval j) := by
  rw [← ofFinset_toFinset_interval, ← ofFinset_toFinset_interval, disjoint_ofFinset]
  exact Interval.adjacent_disjoint h

/-- Adjacent intervals meet end to end but share no point, so they do not touch:
`Touches` is overlap, not adjacency. -/
theorem not_touches_ofInterval_of_adjacent (h : i.Adjacent j) :
    ¬ Touches (ofInterval i) (ofInterval j) :=
  not_touches_iff_disjoint.2 (disjoint_ofInterval_of_adjacent h)

theorem disjoint_ofInterval_of_separated (h : i.Separated j) :
    Disjoint (ofInterval i) (ofInterval j) := by
  rw [← ofFinset_toFinset_interval, ← ofFinset_toFinset_interval, disjoint_ofFinset]
  exact Interval.separated_disjoint h

/-- Two non-reversed intervals meeting at `i.hi = j.lo` join to `[i.lo, j.hi)`. -/
theorem ofInterval_sup_of_adjacent (hi : i.lo ≤ i.hi) (hj : j.lo ≤ j.hi) (h : i.hi = j.lo) :
    ofInterval i ⊔ ofInterval j = ofInterval ⟨i.lo, j.hi⟩ := by
  ext x; simp [Interval.mem_iff]; omega

/-- Cutting a non-reversed interval inside its endpoints tiles its footprint. -/
theorem tiles_splitAt (i : Interval) (cut : Nat) (h : i.lo ≤ cut ∧ cut ≤ i.hi) :
    Tiles (fun b : Bool => bif b then ofInterval (i.splitAt cut).1
      else ofInterval (i.splitAt cut).2) (ofInterval i) :=
  tiles_splitAt' i cut h

@[simp] theorem boundedBy_ofInterval (i : Interval) : (ofInterval i).BoundedBy i.hi :=
  fun _ hx => hx.2

theorem boundedBy_iff_le_ofInterval {f : Footprint} : f.BoundedBy n ↔ f ≤ ofInterval ⟨0, n⟩ := by
  simp [BoundedBy, le_iff_forall_mem]

@[simp] theorem touches_ofInterval_iff {f : Footprint} :
    Touches f (ofInterval i) ↔ ∃ x ∈ f, i.lo ≤ x ∧ x < i.hi := by
  simp [Touches, Interval.mem_iff]

end Silmaril.PossibleString.Footprint
