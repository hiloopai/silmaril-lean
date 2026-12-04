module

public import Silmaril.Prelude.Footprint.Runs.Defs
import Silmaril.Prelude.Footprint.Thms
import Silmaril.Prelude.Interval.Runs.Thms

/-! Proofs for `Silmaril.Prelude.Footprint.Runs.Thms`. -/

public section

namespace Silmaril.Proofs.Prelude.Footprint.Runs

open Silmaril.Footprint Silmaril.Interval Silmaril.Interval.Runs

theorem toRuns_eq_iff' {f : Footprint} (h : f.Finite) {runs : List Interval} :
    f.toRuns h = runs ↔ Runs.Canonical runs ∧ ofRuns runs = f := by
  constructor
  · rintro rfl
    refine ⟨Runs.canonical_ofFinset _, ?_⟩
    ext x
    show Runs.Covers (Runs.ofFinset (f.toFinset h)) x ↔ x ∈ f
    rw [Runs.covers_ofFinset, Silmaril.Footprint.mem_toFinset]
  · rintro ⟨hc, rfl⟩
    refine ((Runs.eq_ofFinset_iff hc).2 fun x => ?_).symm
    rw [Silmaril.Footprint.mem_toFinset]
    rfl

theorem hi_not_mem_ofRuns_cons_cons' {r s : Interval} {runs : List Interval}
    (h : Runs.Canonical (r :: s :: runs)) : r.hi ∉ ofRuns (r :: s :: runs) := by
  intro hx
  have hx' : Runs.Covers (r :: s :: runs) r.hi := hx
  rw [Runs.covers_cons] at hx'
  rcases hx' with hr | hs
  · exact Nat.lt_irrefl _ hr.2
  · exact Nat.lt_irrefl _ ((Runs.canonical_cons_iff.1 h).2.2 _ hs)

end Silmaril.Proofs.Prelude.Footprint.Runs
