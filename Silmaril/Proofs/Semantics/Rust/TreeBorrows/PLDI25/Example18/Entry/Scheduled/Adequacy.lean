module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Adequacy

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18 (Pool Thread)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler
  (Slot Model runtimePool entryT entryS Observe)

variable {program : Example18.OpenCall.Program}

theorem append_steps {step : Example18.OpenCall.LeafStep} {a b c : Pool}
    {is js : List Nat} (run : PoolSteps step a is b) (tail : PoolSteps step b js c) :
    PoolSteps step a (is ++ js) c := by
  induction run with
  | refl => exact tail
  | cons first _ ih => exact .cons first (ih tail)

theorem lift_run {a b : Pool} {is : List Nat}
    (run : PoolSteps (Example18.Activation.Step program) a is b) :
    PoolSteps (Step program) a is b := by
  induction run with
  | refl => exact .refl
  | cons first _ ih =>
    cases first with
    | run lookup effect => exact .cons (.run lookup (of_activation effect)) ih

theorem restrict_run {a b : Pool} {is : List Nat}
    (safe : PoolSafe (Example18.Activation.Step program) a) (run : PoolSteps (Step program) a is b) :
    PoolSteps (Example18.Activation.Step program) a is b ∧
      PoolSafe (Example18.Activation.Step program) b := by
  induction run with
  | refl => exact ⟨.refl, safe⟩
  | cons first _ ih =>
    cases first with
    | run lookup effect =>
      have one := PoolStep.run lookup (activation_of_step (safe .refl lookup) effect)
      obtain ⟨rest, after⟩ := ih (by intro schedule final later index expr atSlot; exact safe (.cons one later) atSlot)
      exact ⟨.cons one rest, after⟩

theorem lift_safe {a : Pool} (safe : PoolSafe (Example18.Activation.Step program) a) :
    PoolSafe (Step program) a := by
  intro is b run i expr lookup
  obtain ⟨next, state, effect⟩ := (restrict_run safe run).2 .refl lookup
  exact ⟨next, state, of_activation effect⟩

private theorem lift_fair {a : Pool} (fair : FairDiverges (Example18.Activation.Step program) a) :
    FairDiverges (Step program) a := by
  obtain ⟨run, fair⟩ := fair
  exact ⟨⟨run.pool, run.schedule, run.start, fun i => lift_run (run.steps i), run.nonempty⟩, fair⟩

private theorem restrict_fair {a : Pool} (safe : PoolSafe (Example18.Activation.Step program) a)
    (fair : FairDiverges (Step program) a) : FairDiverges (Example18.Activation.Step program) a := by
  obtain ⟨run, fair⟩ := fair
  have safeAt (n : Nat) : PoolSafe (Example18.Activation.Step program) (run.pool n) := by
    induction n with
    | zero => exact run.start.symm ▸ safe
    | succ n ih => exact (restrict_run ih (run.steps n)).2
  exact ⟨⟨run.pool, run.schedule, run.start, fun n => (restrict_run (safeAt n) (run.steps n)).1,
    run.nonempty⟩, fair⟩

private theorem singleton_index {thread : Thread} {i : Nat} {x : Thread}
    (lookup : [thread][i]? = some x) : i = 0 := by
  cases i <;> simp_all

private theorem next_pool {e : Source.Expr} {s : Sparse.State} {i : Nat} {next : Slot} {b : Pool}
    (unique : ∀ {thread state}, Step program s e thread state → (thread, state) = next)
    (step : PoolStep (Step program) (runtimePool (.inl e, s)) i b) :
    i = 0 ∧ b = runtimePool next := by
  cases step with
  | run lookup effect =>
    have idx : i = 0 := singleton_index lookup
    subst i
    rename_i e' thread state
    have eq : e' = e := by simpa [runtimePool] using lookup.symm
    subst e'
    have equal := unique effect
    rw [← equal]
    exact ⟨rfl, rfl⟩

theorem prefix_run {n : Nat} {a b : Slot} (p : Prefix program n a b) :
    PoolSteps (Step program) (runtimePool a) (List.replicate n 0) (runtimePool b) := by
  induction p with
  | done => exact .refl
  | advance first _ _ ih =>
    exact .cons (.run rfl first) ih

theorem prefix_safe {n : Nat} {a b : Slot}
    (p : Prefix program n a b) (safe : PoolSafe (Step program) (runtimePool b)) :
    PoolSafe (Step program) (runtimePool a) := by
  induction p with
  | done => exact safe
  | advance first unique _ ih =>
    intro schedule last run i e lookup
    cases run with
    | refl =>
      have idx : i = 0 := singleton_index lookup
      subst i
      simp [runtimePool] at lookup
      subst e
      exact ⟨_, _, first⟩
    | cons chosen rest =>
      obtain ⟨_, rfl⟩ := next_pool unique chosen
      exact ih safe rest lookup

theorem prefix_return {n : Nat} {a b : Slot} (p : Prefix program n a b)
    {schedule : List Nat} {last : Pool} {v : Source.Result}
    (run : PoolSteps (Step program) (runtimePool a) schedule last)
    (returned : last.threads[0]? = some (.inr v)) :
    ∃ rest, schedule = List.replicate n 0 ++ rest ∧
      PoolSteps (Step program) (runtimePool b) rest last := by
  induction p generalizing schedule with
  | done => exact ⟨_, rfl, run⟩
  | advance first unique _ ih =>
    cases run with
    | refl => simp [runtimePool] at returned
    | cons head tail =>
      obtain ⟨rfl, rfl⟩ := next_pool unique head
      obtain ⟨rest, rfl, run⟩ := ih tail
      exact ⟨rest, rfl, run⟩

private theorem nil_run {step : Example18.OpenCall.LeafStep} {a b : Pool}
    (run : PoolSteps step a [] b) : a = b := by
  cases run
  rfl

private theorem first_at_zero {step : Example18.OpenCall.LeafStep} {a : Slot} {b : Pool}
    {i : Nat} {rest : List Nat} (run : PoolSteps step (runtimePool a) (i :: rest) b) : i = 0 := by
  cases run with
  | cons first _ =>
    cases first with
    | run lookup _ => exact singleton_index lookup

private theorem remove_first {e : Source.Expr} {s : Sparse.State} {next : Slot}
    (unique : ∀ {thread state}, Step program s e thread state → (thread, state) = next)
    (fair : FairDiverges (Step program) (runtimePool (.inl e, s))) :
    FairDiverges (Step program) (runtimePool next) := by
  obtain ⟨run, fair⟩ := fair
  have start := run.steps 0
  rw [run.start] at start
  cases h : run.schedule 0 with
  | nil => exact (run.nonempty 0 h).elim
  | cons i rest =>
    rw [h] at start
    cases start with
    | cons chosen tail =>
      obtain ⟨_, rfl⟩ := next_pool unique chosen
      cases rest with
      | nil =>
        have eq : runtimePool next = run.pool 1 := nil_run tail
        exact ⟨⟨fun n => run.pool (n + 1), fun n => run.schedule (n + 1), eq.symm,
          fun n => run.steps (n + 1), fun n => run.nonempty (n + 1)⟩, fun n => fair (n + 1)⟩
      | cons j rest =>
        let shortened : ScheduledRun (Step program) (runtimePool next) := {
          pool := fun n => if n = 0 then runtimePool next else run.pool n
          schedule := fun n => if n = 0 then j :: rest else run.schedule n
          start := by simp
          steps := fun n => by
            cases n with
            | zero => simpa using tail
            | succ n => simpa using run.steps (n + 1)
          nonempty := fun n => by
            cases n with
            | zero => simp
            | succ n => simpa using run.nonempty (n + 1) }
        refine ⟨shortened, ?_⟩
        intro n index active
        cases n with
        | zero =>
          obtain ⟨_, lookup⟩ := active
          have atZero : index = 0 := singleton_index lookup
          have firstIndex : j = 0 := first_at_zero tail
          simp [shortened, firstIndex, atZero]
        | succ n =>
          exact (by simpa [shortened] using fair (n + 1) index (by simpa [shortened] using active))

private theorem prepend_first {e : Source.Expr} {s : Sparse.State} {next : Slot}
    (first : Step program s e next.1 next.2)
    (fair : FairDiverges (Step program) (runtimePool next)) :
    FairDiverges (Step program) (runtimePool (.inl e, s)) := by
  obtain ⟨run, fair⟩ := fair
  let extended : ScheduledRun (Step program) (runtimePool (.inl e, s)) := {
    pool := fun | 0 => runtimePool (.inl e, s) | n + 1 => run.pool n
    schedule := fun | 0 => [0] | n + 1 => run.schedule n
    start := rfl
    steps := fun n => by
      cases n with
      | zero =>
        change PoolSteps _ (runtimePool (.inl e, s)) [0] (run.pool 0)
        rw [run.start]
        exact .cons (.run rfl first) .refl
      | succ n => exact run.steps n
    nonempty := fun n => by
      cases n with
      | zero => simp
      | succ n => exact run.nonempty n }
  refine ⟨extended, ?_⟩
  intro n index active
  cases n with
  | zero =>
    obtain ⟨_, lookup⟩ := active
    have atZero : index = 0 := singleton_index lookup
    simp [extended, atZero]
  | succ n => exact fair n index active

private theorem prefix_divergence {n : Nat} {a b : Slot} (p : Prefix program n a b) :
    FairDiverges (Step program) (runtimePool a) ↔ FairDiverges (Step program) (runtimePool b) := by
  induction p with
  | done => exact Iff.rfl
  | advance first unique _ ih =>
    exact ⟨fun fair => ih.mp (remove_first unique fair), fun fair => prepend_first first (ih.mpr fair)⟩

theorem prefix_adequacy_of_post_entry {m : Model} {t s : Sparse.State} {target source : Slot} {n : Nat}
    (targetPrefix : Prefix m.targetProgram n target (entryT m t))
    (sourcePrefix : Prefix m.sourceProgram n source (entryS m s))
    (sourceSafe : PoolSafe (Example18.Activation.Step m.sourceProgram) (runtimePool (entryS m s)))
    (postEntry :
      (FairDiverges (Example18.Activation.Step m.targetProgram) (runtimePool (entryT m t)) →
        FairDiverges (Example18.Activation.Step m.sourceProgram) (runtimePool (entryS m s))) ∧
      (∀ {schedule : List Nat} {last : Pool} {v : Source.Result},
        PoolSteps (Example18.Activation.Step m.targetProgram) (runtimePool (entryT m t)) schedule last →
        last.threads[0]? = some (.inr v) →
        ∃ schedule' sourceLast,
          PoolSteps (Example18.Activation.Step m.sourceProgram) (runtimePool (entryS m s)) schedule' sourceLast ∧
          sourceLast.threads[0]? = some (.inr (.val [])) ∧ Observe m (v, last.state) (.val [], sourceLast.state)) ∧
      PoolSafe (Example18.Activation.Step m.targetProgram) (runtimePool (entryT m t))) :
    Refinement m target source := by
  obtain ⟨fair, returns, targetSafe⟩ := postEntry
  refine ⟨?_, ?_, prefix_safe targetPrefix (lift_safe targetSafe), prefix_safe sourcePrefix (lift_safe sourceSafe)⟩
  · intro fromInitial
    exact (prefix_divergence sourcePrefix).mpr
      (lift_fair (fair (restrict_fair targetSafe ((prefix_divergence targetPrefix).mp fromInitial))))
  · intro schedule last v run returned
    obtain ⟨rest, _, targetRun⟩ := prefix_return targetPrefix run returned
    obtain ⟨sourceSchedule, sourceLast, sourceRun, sourceReturned, obs⟩ :=
      returns (restrict_run targetSafe targetRun).1 returned
    exact ⟨_, sourceLast, append_steps (prefix_run sourcePrefix) (lift_run sourceRun), sourceReturned, obs⟩

theorem prefix_adequacy {m : Model} {t s : Sparse.State} {target source : Slot} {n : Nat}
    (targetPrefix : Prefix m.targetProgram n target (entryT m t))
    (sourcePrefix : Prefix m.sourceProgram n source (entryS m s))
    (reserved : Reserved m t s)
    (sourceSafe : PoolSafe (Example18.Activation.Step m.sourceProgram) (runtimePool (entryS m s))) :
    Refinement m target source :=
  prefix_adequacy_of_post_entry targetPrefix sourcePrefix sourceSafe
    (Example18.PhaseScheduler.scheduler_adequacy reserved.programs reserved.world reserved.site sourceSafe)

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Adequacy
