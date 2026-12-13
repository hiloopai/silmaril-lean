module

public import Silmaril.Machine.InfTrace.Defs

public section

namespace Silmaril.Proofs.Machine.InfTrace

open Silmaril.Machine.InfTrace

variable {State Event : Type*} {step : State → List Event → State → Prop}
variable {s t : State} {evs : List Event}

theorem exists_splice (pre : Silmaril.Machine.Trace.Runs step s evs t) (tail : InfRuns step t) :
    ∃ run : InfRuns step s, ∃ n, run.prefixEvents n = evs ∧
      ∀ i, run.states (i + n) = tail.states i ∧ run.events (i + n) = tail.events i := by
  induction pre with
  | refl => exact ⟨tail, 0, rfl, fun _ => ⟨rfl, rfl⟩⟩
  | cons h _ ih =>
    obtain ⟨rest, n, he, ht⟩ := ih tail
    refine ⟨InfRuns.cons h rest, n + 1, ?_, ht⟩
    rw [InfRuns.prefixEvents, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    exact congrArg (_ ++ ·) he

end Silmaril.Proofs.Machine.InfTrace
