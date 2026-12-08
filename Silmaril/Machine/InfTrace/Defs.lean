module

public import Silmaril.Machine.Trace

/-! # Infinite labeled executions and their finite-prefix projections

An infinite execution is a machine that runs forever: a function `Nat → State`
together with per-step event lists, all coherently related by the transition
relation. This complements `Machine.Trace.Runs` (finite executions) and
`Foundations.InfiniteTrace` (unlabeled infinite paths from the state graph).

**Stream/events seam.** `EventStream Event` is shared across modules that
model infinite observation sequences, including UB-trace and memory-model
analyses. Import `Silmaril.Machine.InfTrace` to obtain the type.

**Coherent witness.** `InfRuns` bundles the state sequence, the per-step event
lists, and a proof that every consecutive pair of states is related by an
actual transition. This single record is the "coherent state/step witness"
required for infinite executions.

**Silent steps.** A step emitting an empty event list is *silent*. `InfRuns`
makes no assumption about which steps are silent; `prefixEvents` and
`prefixRuns` are defined uniformly. The move predicate `Silmaril.Machine.Trace.Moves`
erases labels and is used in `Silmaril.Machine.Trace.Diverges`; `InfRuns.silent`
constructs the matching unlabeled path.
-/

@[expose] public section

namespace Silmaril.Machine.InfTrace

universe u v

/-- An infinite stream of per-step event lists: the shared seam for modules
that observe infinite execution behaviors (infinite traces, UB analysis, and
memory models). Concretely a function `Nat → List Event`; each index is a
step, its value the events emitted at that step (possibly empty for silent
steps). -/
abbrev EventStream (Event : Type v) : Type v := Nat → List Event

/-- A coherent infinite labeled execution.

* `states n` — the machine state *before* step `n`;
* `events n` — events emitted *during* step `n` (may be `[]` for silent steps);
* `initial_eq` — `states 0` is the declared starting state;
* `coherent n` — there is an actual transition from `states n` on `events n`
  to `states (n + 1)`.

The record is parametric over the state type `State`, the event type `Event`,
the step relation `step`, and the initial state `initial`. -/
structure InfRuns {State : Type u} {Event : Type v}
    (step : State → List Event → State → Prop) (initial : State) where
  /-- The state sequence. `states 0 = initial`. -/
  states : Nat → State
  /-- Per-step event lists (`EventStream Event`). -/
  events : EventStream Event
  /-- The first state matches the initial state. -/
  initial_eq : states 0 = initial
  /-- Every step is an actual transition of the machine. -/
  coherent : ∀ n, step (states n) (events n) (states (n + 1))

namespace InfRuns

variable {State : Type u} {Event : Type v}
variable {step : State → List Event → State → Prop} {s : State}

/-- The flat event sequence of the first `n` steps.
`prefixEvents 0 = []` and `prefixEvents (n + 1) = prefixEvents n ++ events n`. -/
def prefixEvents (run : InfRuns step s) (n : Nat) : List Event :=
  (List.range n).flatMap run.events

@[simp] theorem prefixEvents_zero (run : InfRuns step s) : run.prefixEvents 0 = [] := rfl

theorem prefixEvents_succ (run : InfRuns step s) (n : Nat) :
    run.prefixEvents (n + 1) = run.prefixEvents n ++ run.events n := by
  simp [prefixEvents, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil]

/-- Prepend one transition to an `InfRuns`. -/
def cons {evs : List Event} {next : State}
    (hstep : step s evs next) (tail : InfRuns step next) : InfRuns step s where
  states n := match n with | 0 => s | n + 1 => tail.states n
  events n := match n with | 0 => evs | n + 1 => tail.events n
  initial_eq := rfl
  coherent n := by
    match n with
    | 0 =>
      show step s evs (tail.states 0)
      rw [tail.initial_eq]; exact hstep
    | n + 1 => exact tail.coherent n

/-- The finite prefix of length `n` is a valid `Runs`. -/
def prefixRuns (run : InfRuns step s) :
    ∀ n, Machine.Trace.Runs step s (run.prefixEvents n) (run.states n)
  | 0 => by
      simp only [prefixEvents_zero]
      rw [run.initial_eq]
      exact .refl s
  | n + 1 => by
      rw [prefixEvents_succ]
      exact (run.prefixRuns n).append (.single (run.coherent n))

/-- The underlying state path is an unlabeled infinite trace. -/
theorem silent (run : InfRuns step s) :
    Silmaril.InfiniteTrace (Machine.Trace.Moves step) s := by
  apply InfiniteTrace.coinduct (fun a => ∃ n, run.states n = a) _ ⟨0, run.initial_eq⟩
  intro a ⟨n, hn⟩
  exact ⟨run.states (n + 1), ⟨run.events n, hn ▸ run.coherent n⟩, n + 1, rfl⟩

/-- Construct an `InfRuns` from a productive coinductive witness.
Uses `Classical.choice` to pick events and next states. -/
noncomputable def coinduct (P : State → Prop)
    (step_ev : ∀ a, P a → ∃ evs b, step a evs b ∧ P b)
    {initial : State} (init : P initial) : InfRuns step initial := by
  classical
  let nextState : {x // P x} → {x // P x} := fun x =>
    ⟨Classical.choose (Classical.choose_spec (step_ev x.1 x.2)),
     (Classical.choose_spec (Classical.choose_spec (step_ev x.1 x.2))).2⟩
  let eventsOf : {x // P x} → List Event := fun x =>
    Classical.choose (step_ev x.1 x.2)
  let seq : Nat → {x // P x} := fun n => nextState^[n] ⟨initial, init⟩
  refine ⟨fun n => (seq n).1, fun n => eventsOf (seq n), rfl, fun n => ?_⟩
  have hstep := (Classical.choose_spec (Classical.choose_spec (step_ev (seq n).1 (seq n).2))).1
  simpa only [seq, nextState, eventsOf, Function.iterate_succ_apply'] using hstep

/-- Map an `InfRuns` along a simulation. -/
def map {State' : Type*} {Event' : Type*}
    {step' : State' → List Event' → State' → Prop}
    (f : State → State') (g : List Event → List Event')
    (preserves : ∀ a evs b, step a evs b → step' (f a) (g evs) (f b))
    (run : InfRuns step s) : InfRuns step' (f s) where
  states n := f (run.states n)
  events n := g (run.events n)
  initial_eq := congrArg f run.initial_eq
  coherent n := preserves _ _ _ (run.coherent n)

end InfRuns

end Silmaril.Machine.InfTrace
