module

public import Silmaril.Prelude.PossibleString.Footprint.Runs.Defs
public import Silmaril.Prelude.PossibleString.Footprint.Interval.Thms
public import Silmaril.Prelude.PossibleString.Runs.Thms
import Silmaril.Proofs.Prelude.PossibleString.FootprintRuns

/-!
# Footprints of run lists: theorems

`ofRuns` sends the empty list to `⊥`, a cons to a join with `ofInterval`, and agrees with
`Runs.ofFinset` and `Runs.normalize`. Canonical run lists are determined by their
footprint (`ofRuns_inj_of_canonical`); `toRuns` gives the canonical runs of any finite
footprint (`exists_unique_runs`). Consecutive canonical runs leave a hole
(`hi_not_mem_ofRuns_cons_cons`).
-/

public section

namespace Silmaril.PossibleString.Footprint

open Silmaril.Proofs.Prelude.PossibleString.FootprintRuns

variable {runs runs' : List Interval} {x : Nat}

@[simp] theorem mem_ofRuns : x ∈ ofRuns runs ↔ Runs.Covers runs x := Iff.rfl

@[simp] theorem ofRuns_nil : ofRuns [] = ⊥ := by
  ext x; simp

@[simp] theorem ofRuns_cons (r : Interval) (rs : List Interval) :
    ofRuns (r :: rs) = ofInterval r ⊔ ofRuns rs := by
  ext x; simp

@[simp] theorem ofRuns_append (rs ss : List Interval) : ofRuns (rs ++ ss) = ofRuns rs ⊔ ofRuns ss := by
  ext x; simp

theorem ofRuns_eq_ofFinset (runs : List Interval) : ofRuns runs = ofFinset (Runs.toFinset runs) := by
  ext x; simp

@[simp] theorem finite_ofRuns (runs : List Interval) : (ofRuns runs).Finite :=
  ofRuns_eq_ofFinset runs ▸ finite_ofFinset _

@[simp] theorem ofRuns_ofFinset (s : Finset Nat) : ofRuns (Runs.ofFinset s) = ofFinset s := by
  ext x; simp

@[simp] theorem ofRuns_normalize (family : List Interval) :
    ofRuns (Runs.normalize family) = ofRuns family := by
  ext x; simp

/-- Canonical run lists with the same footprint are equal. -/
theorem ofRuns_inj_of_canonical (h : Runs.Canonical runs) (h' : Runs.Canonical runs') :
    ofRuns runs = ofRuns runs' ↔ runs = runs' :=
  ⟨fun e => Runs.eq_of_covers_iff h h' fun x => by rw [← mem_ofRuns, e, mem_ofRuns], congrArg _⟩

theorem canonical_toRuns (f : Footprint) (h : f.Finite) : Runs.Canonical (f.toRuns h) :=
  Runs.canonical_ofFinset _

@[simp] theorem ofRuns_toRuns (f : Footprint) (h : f.Finite) : ofRuns (f.toRuns h) = f := by
  rw [toRuns, ofRuns_ofFinset, ofFinset_toFinset]

/-- A run list is the maximal-run list of a finite footprint exactly when it is canonical
and covers that footprint. -/
theorem toRuns_eq_iff {f : Footprint} (h : f.Finite) :
    f.toRuns h = runs ↔ Runs.Canonical runs ∧ ofRuns runs = f :=
  toRuns_eq_iff' h

/-- Every finite footprint has exactly one canonical run list. -/
theorem exists_unique_runs {f : Footprint} (h : f.Finite) :
    ∃! runs, Runs.Canonical runs ∧ ofRuns runs = f :=
  ⟨f.toRuns h, ⟨canonical_toRuns f h, ofRuns_toRuns f h⟩, fun _ hr => ((toRuns_eq_iff h).2 hr).symm⟩

/-- The end of a canonical run is a hole when another run follows it. -/
theorem hi_not_mem_ofRuns_cons_cons {r s : Interval} (h : Runs.Canonical (r :: s :: runs)) :
    r.hi ∉ ofRuns (r :: s :: runs) :=
  hi_not_mem_ofRuns_cons_cons' h

end Silmaril.PossibleString.Footprint
