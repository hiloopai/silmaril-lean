module

public import Silmaril.Semantics.Brookes.Divergence.Simulation.Pure.Thms
import Silmaril.Semantics.Brookes.Divergence.Thms

public section

namespace Silmaril.Semantics.Brookes.Divergence.Simulation.Pure.Regression

universe u

abbrev Control := Option Bool × Option Bool

private def pureOnce (Store : Type u) (a : Bool) : Machine Store (Option Bool) Bool :=
  Machine.once (Round.pure a)

def parallel (Store : Type u) : Machine Store Control (Bool × Bool) :=
  (pureOnce Store true).parallel (pureOnce Store false)

private theorem once_start {Store : Type u} (a : Bool) :
    (pureOnce Store a).Steps none .silent (some a) :=
  ⟨a, ⟨rfl, rfl⟩, rfl⟩

private theorem once_step {Store : Type u} {a : Bool} {x next : Option Bool} {label : Label Store}
    (step : (pureOnce Store a).Steps x label next) :
    x = none ∧ label = .silent ∧ next = some a := by
  cases x with
  | none =>
      obtain ⟨b, ⟨rfl, rfl⟩, rfl⟩ := step
      exact ⟨rfl, rfl, rfl⟩
  | some _ => exact False.elim step

/-- The first scheduler step has two distinct destinations. -/
theorem two_initial_steps (Store : Type u) :
    (parallel Store).Steps (none, none) .silent (some true, none) ∧
      (parallel Store).Steps (none, none) .silent (none, some false) ∧
      (some true, (none : Option Bool)) ≠ (none, some false) :=
  ⟨Machine.parallel_steps_iff.mpr (.inl ⟨once_start true, rfl⟩),
    Machine.parallel_steps_iff.mpr (.inr ⟨once_start false, rfl⟩), by decide⟩

private def remaining : Option Bool → Nat
  | none => 1
  | some _ => 0

private def rank (x : Control) : Nat :=
  remaining x.1 + remaining x.2

private theorem silent_step {Store : Type u} {x : Control} {label : Label Store} {next : Control}
    (step : (parallel Store).Steps x label next) : label = .silent ∧ rank next < rank x := by
  rcases Machine.parallel_steps_iff.mp step with ⟨left, right_same⟩ | ⟨right, left_same⟩
  · obtain ⟨start, label_eq, finish⟩ := once_step left
    exact ⟨label_eq, by simp [rank, remaining, right_same, start, finish]⟩
  · obtain ⟨start, label_eq, finish⟩ := once_step right
    exact ⟨label_eq, by simp [rank, remaining, left_same, start, finish]⟩

private theorem progress (Store : Type u) (x : Control) :
    (∃ a, (parallel Store).inspect x = .inl a) ∨
      ∃ next, (parallel Store).Steps x .silent next := by
  obtain ⟨left, right⟩ := x
  cases left with
  | none =>
      exact .inr ⟨(some true, right), Machine.parallel_steps_iff.mpr (.inl ⟨once_start true, rfl⟩)⟩
  | some a =>
      cases right with
      | none =>
          exact .inr ⟨(some a, some false),
            Machine.parallel_steps_iff.mpr (.inr ⟨once_start false, rfl⟩)⟩
      | some b => exact .inl ⟨(a, b), rfl⟩

private theorem reachable_slots {Store : Type u} {x : Control}
    (reached : (parallel Store).SilentReachable (none, none) x) :
    (x.1 = none ∨ x.1 = some true) ∧ (x.2 = none ∨ x.2 = some false) := by
  induction reached with
  | refl => exact ⟨.inl rfl, .inl rfl⟩
  | tail _ step ih =>
      rcases Machine.parallel_steps_iff.mp step with ⟨left, right_same⟩ | ⟨right, left_same⟩
      · exact ⟨.inr (once_step left).2.2, by simpa only [right_same] using ih.2⟩
      · exact ⟨by simpa only [left_same] using ih.1, .inr (once_step right).2.2⟩

private theorem common {Store : Type u} {x : Control} {a : Bool × Bool}
    (reached : (parallel Store).SilentReachable (none, none) x)
    (returned : (parallel Store).inspect x = .inl a) : a = (true, false) := by
  obtain ⟨left, right⟩ := reachable_slots reached
  rcases left with left | left <;> rcases right with right | right <;>
    simp [parallel, Machine.parallel, pureOnce, Machine.once, left, right] at returned
  exact returned.symm

/-- Both schedules have the observations of the immediate return. The control
type also permits unreachable terminal pairs with other values. -/
theorem parallel_observations (Store : Type u) :
    (parallel Store).ObservationsLE (none, none) (Machine.returning (true, false)) () ∧
      (Machine.returning (true, false)).ObservationsLE () (parallel Store) (none, none) := by
  obtain ⟨⟨forward, _, hforward⟩, ⟨backward, _, hbackward⟩⟩ :=
    Machine.WeakSimulation.pure_returning (parallel Store) (none, none) (true, false)
      rank (@silent_step Store) (progress Store) (@common Store)
  exact ⟨forward.observationsLE hforward, backward.observationsLE hbackward⟩

end Silmaril.Semantics.Brookes.Divergence.Simulation.Pure.Regression
