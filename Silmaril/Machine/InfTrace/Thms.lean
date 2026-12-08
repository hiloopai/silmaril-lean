module

public import Silmaril.Machine.InfTrace.Defs
public import Silmaril.Machine.ObsTrace.Defs

/-! # Infinite labeled executions: conservativity and projection theorems

PROVED (standard axioms only):

* `InfRuns.conservativity` — every finite prefix of an infinite execution is
  a valid `Runs`. An implementation that only admits finite executions may
  still correctly model any prefix of an infinite one.
* `InfRuns.inf_of_runs_diverge` — from a `Runs` to a state that itself admits
  an `InfRuns`, we can splice them into one `InfRuns` from the original
  initial state.
* `InfRuns.of_infTrace` — an unlabeled `InfiniteTrace` over a labeled step
  lifts to an `InfRuns` using `coinduct` and `Classical.choice` to pick events.
* `InfRuns.of_diverge` — a diverging execution (in the sense of
  `Machine.Trace.Diverges`) produces an `InfRuns`.
* `InfRuns.toObsTrace` — convert an `InfRuns` to an `ObsTrace.infinite` stream,
  the shared observation carrier for `BehSet.ObsBehSet` and UB-erasure.
-/

@[expose] public section

namespace Silmaril.Machine.InfTrace

universe u v

namespace InfRuns

variable {State : Type u} {Event : Type v}
variable {step : State → List Event → State → Prop} {s : State}

/-- Conservativity: every finite prefix of an infinite execution is a valid
`Runs` from the same initial state. -/
theorem conservativity (run : InfRuns step s) (n : Nat) :
    ∃ final, Machine.Trace.Runs step s (run.prefixEvents n) final :=
  ⟨run.states n, run.prefixRuns n⟩

/-- Splice a finite `Runs` to a point `t` with an infinite execution from `t`:
the result is an `InfRuns` from the original starting state `s`. -/
noncomputable def inf_of_runs_diverge {t : State} {evs : List Event}
    (prefix_run : Machine.Trace.Runs step s evs t)
    (tail : InfRuns step t) : InfRuns step s :=
  Classical.choice (by
    induction prefix_run with
    | refl => exact ⟨tail⟩
    | cons hstep _ ih => exact ⟨cons hstep (Classical.choice (ih tail))⟩)

/-- An unlabeled `InfiniteTrace` over a labeled step lifts to an `InfRuns`.
Events are chosen by `Classical.choice`. -/
noncomputable def of_infTrace (h : Silmaril.InfiniteTrace (Machine.Trace.Moves step) s) :
    InfRuns step s :=
  coinduct (Silmaril.InfiniteTrace (Machine.Trace.Moves step))
    (fun a ha => by
      obtain ⟨b, ⟨evs, hstep⟩, hb⟩ := ha.unfold
      exact ⟨evs, b, hstep, hb⟩)
    h

/-- A diverging execution produces an `InfRuns`. -/
noncomputable def of_diverge (h : Machine.Trace.Diverges step s) : InfRuns step s :=
  of_infTrace h

/-- Convert an `InfRuns` to the shared `ObsTrace` observation carrier.
The result is `ObsTrace.infinite run.events`: the stream of per-step event
lists, which may include silent steps (empty lists).

This is the connection point between `InfRuns` and `BehSet.ObsBehSet`:
place `run.toObsTrace` into an `ObsBehSet Event` to combine it with finite
trace sets under a uniform lattice. -/
def toObsTrace (run : InfRuns step s) : Silmaril.Machine.ObsTrace.ObsTrace Event :=
  .infinite run.events

end InfRuns

end Silmaril.Machine.InfTrace
