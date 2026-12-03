module

public import Silmaril.Prelude.PossibleString.Footprint.Runs.Defs
import Silmaril.Prelude.PossibleString.Footprint.Thms
import Silmaril.Prelude.PossibleString.Runs.Thms

/-! Proofs for `Silmaril.Prelude.PossibleString.Footprint.Runs.Thms`. -/

public section

namespace Silmaril.Proofs.Prelude.PossibleString.FootprintRuns

open Silmaril.PossibleString Silmaril.PossibleString.Footprint

theorem toRuns_eq_iff' {f : Footprint} (h : f.Finite) {runs : List Interval} :
    f.toRuns h = runs ↔ Runs.Canonical runs ∧ ofRuns runs = f := by
  constructor
  · rintro rfl
    refine ⟨Runs.canonical_ofFinset _, ?_⟩
    ext x
    show Runs.Covers (Runs.ofFinset (f.toFinset h)) x ↔ x ∈ f
    rw [Runs.covers_ofFinset, mem_toFinset]
  · rintro ⟨hc, rfl⟩
    refine ((Runs.eq_ofFinset_iff hc).2 fun x => ?_).symm
    rw [mem_toFinset]
    rfl

theorem hi_not_mem_ofRuns_cons_cons' {r s : Interval} {runs : List Interval}
    (h : Runs.Canonical (r :: s :: runs)) : r.hi ∉ ofRuns (r :: s :: runs) := by
  intro hx
  have hx' : Runs.Covers (r :: s :: runs) r.hi := hx
  rw [Runs.covers_cons] at hx'
  rcases hx' with hr | hs
  · exact Nat.lt_irrefl _ hr.2
  · exact Nat.lt_irrefl _ ((Runs.canonical_cons_iff.1 h).2.2 _ hs)

end Silmaril.Proofs.Prelude.PossibleString.FootprintRuns
