module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Match

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall (Program ResultRel)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain
  (singleton_project singleton_replay singleton_safe singleton_return)

variable {target source : Program} {world : World} {observe : ResultRel}
variable {sim : Simulation target source world observe}

private theorem pool_injective {a b : Config} (eq : a.pool = b.pool) : a = b := by
  have threads : [asThread a.1] = [asThread b.1] := congrArg Concurrent.Pool.threads eq
  exact Prod.ext (asThread_injective (List.cons.inj threads).1) (congrArg Concurrent.Pool.state eq)

private theorem fair_round {p : Config} {count i : Nat} (positive : 0 < count)
    (active : p.pool.Active i) : i ∈ List.replicate count 0 := by
  obtain ⟨e, lookup⟩ := active
  change [asThread p.1][i]? = some (.inl e) at lookup
  have index : i = 0 := by cases i <;> simp_all
  subst i
  simp [Nat.ne_of_gt positive]

theorem stream_schedules {initial : Config} {program : Program} (run : Stream program initial) :
    ∃ scheduled : Concurrent.ScheduledRun (Entry.Scheduled.Step program) initial.pool,
      scheduled.Fair ∧ ∀ n, scheduled.pool n = (run.point n).pool ∧
        scheduled.schedule n = List.replicate (run.count n) 0 := by
  let scheduled : Concurrent.ScheduledRun (Entry.Scheduled.Step program) initial.pool :=
    ⟨fun n => (run.point n).pool, fun n => List.replicate (run.count n) 0, congrArg Config.pool run.start,
      fun n => singleton_replay (run.steps n), fun n => by simp [Nat.ne_of_gt (run.positive n)]⟩
  exact ⟨scheduled, fun n _ => fair_round (run.positive n), fun _ => ⟨rfl, rfl⟩⟩

theorem project_schedule {initial : Config} {program : Program}
    (run : Concurrent.ScheduledRun (Entry.Scheduled.Step program) initial.pool) :
    ∃ stream : Stream program initial, ∀ n,
      (stream.point n).pool = run.pool n ∧ run.schedule n = List.replicate (stream.count n) 0 := by
  have singleton (n : Nat) : ∃ e, (run.pool n).threads = [asThread e] := by
    induction n with
    | zero => exact ⟨initial.1, by rw [run.start]; rfl⟩
    | succ n ih =>
      obtain ⟨e, shape⟩ := ih
      obtain ⟨out, _, next, _⟩ := singleton_project (e := e) (run.steps n) shape
      exact ⟨out, next⟩
  let point (n : Nat) : Config := ((singleton n).choose, (run.pool n).state)
  have physical (n : Nat) : (point n).pool = run.pool n := by
    have shape := (singleton n).choose_spec
    change ⟨[asThread (singleton n).choose], (run.pool n).state⟩ = run.pool n
    rw [← shape]
  have steps (n : Nat) : Trace program (run.schedule n).length (point n) (point (n + 1)) ∧
      run.schedule n = List.replicate (run.schedule n).length 0 := by
    obtain ⟨out, trace, shape, selections⟩ := singleton_project (e := (point n).1) (run.steps n) (singleton n).choose_spec
    have same : (out, (run.pool (n + 1)).state) = point (n + 1) := by
      apply pool_injective
      rw [physical]
      change ⟨[asThread out], (run.pool (n + 1)).state⟩ = run.pool (n + 1)
      rw [← shape]
    have runTo : Trace program (run.schedule n).length (point n) (out, (run.pool (n + 1)).state) := trace
    exact ⟨same ▸ runTo, selections⟩
  exact ⟨⟨point, fun n => (run.schedule n).length, pool_injective ((physical 0).trans run.start),
      fun n => (steps n).1, fun n => List.length_pos_iff.mpr (run.nonempty n)⟩,
    fun n => ⟨physical n, (steps n).2⟩⟩

private theorem first_progress {initialT initialS : Config} {rank : Nat}
    {run : Stream target initialT} (matched : Match sim run initialS rank) (i : Nat) :
    ∃ j, i ≤ j ∧ 0 < matched.sourceCount j ∧ matched.sourceAt i = matched.sourceAt j ∧
      (∀ k, i ≤ k → k < j → matched.sourceCount k = 0) := by
  by_cases still : matched.sourceCount i = 0
  · obtain ⟨j, later, positive, same, skipped⟩ := first_progress matched (i + 1)
    have idle := matched.steps i
    rw [still] at idle
    refine ⟨j, by omega, positive, (Prod.ext idle.1 idle.2).trans same, ?_⟩
    intro k lo hi
    by_cases sameIndex : k = i
    · simpa only [sameIndex] using still
    · exact skipped k (by omega) hi
  · exact ⟨i, Nat.le_refl _, Nat.pos_of_ne_zero still, rfl, fun _ lo hi => False.elim (Nat.not_lt_of_ge lo hi)⟩
termination_by matched.rankAt i
decreasing_by exact matched.stutter i still

theorem reblock {initialT initialS : Config} {rank : Nat}
    {run : Stream target initialT} (matched : Match sim run initialS rank) :
    Nonempty (Reblocked matched) := by
  let positiveIndex (i : Nat) := (first_progress matched i).choose
  let chosen (i : Nat) := (first_progress matched i).choose_spec
  let index : Nat → Nat := Nat.rec 0 (fun _ i => positiveIndex i + 1)
  let schedule (n : Nat) := List.replicate (matched.sourceCount (positiveIndex (index n))) 0
  have steps (n : Nat) :
      Concurrent.PoolSteps (Entry.Scheduled.Step source) (matched.sourceAt (index n)).pool (schedule n)
        (matched.sourceAt (index (n + 1))).pool := by
    have trace := matched.steps (positiveIndex (index n))
    have run := singleton_replay trace
    rw [← (chosen (index n)).2.2.1] at run
    exact run
  let scheduled : Concurrent.ScheduledRun (Entry.Scheduled.Step source) initialS.pool :=
    ⟨fun n => (matched.sourceAt (index n)).pool, schedule, congrArg Config.pool matched.start, steps,
      fun n => by simpa [schedule] using Nat.ne_of_gt (chosen (index n)).2.1⟩
  exact ⟨⟨scheduled, fun n _ => fair_round (chosen (index n)).2.1, index, rfl, fun _ => rfl,
    fun n => ⟨positiveIndex (index n), (chosen (index n)).1, rfl,
      (chosen (index n)).2.2.2, (chosen (index n)).2.1, rfl⟩⟩⟩

theorem match_singleton_schedule {initialT initialS : Config} {rank : Nat}
    (actual : Concurrent.ScheduledRun (Entry.Scheduled.Step target) initialT.pool)
    (held : sim.related rank initialT initialS) :
    ∃ stream : Stream target initialT,
      (∀ n, (stream.point n).pool = actual.pool n ∧ actual.schedule n = List.replicate (stream.count n) 0) ∧
      ∃ matched : Match sim stream initialS rank, Nonempty (Reblocked matched) := by
  obtain ⟨stream, exactTrace⟩ := project_schedule actual
  obtain ⟨matched⟩ := match_stream stream held
  exact ⟨stream, exactTrace, matched, reblock matched⟩

theorem fair_divergence {initialT initialS : Config} {rank : Nat}
    (held : sim.related rank initialT initialS)
    (diverges : Concurrent.FairDiverges (Entry.Scheduled.Step target) initialT.pool) :
    Concurrent.FairDiverges (Entry.Scheduled.Step source) initialS.pool := by
  obtain ⟨actual, _⟩ := diverges
  obtain ⟨_, _, _, ⟨res⟩⟩ := match_singleton_schedule actual held
  exact ⟨res.sourceRun, res.fair⟩

theorem singleton_adequacy {initialT initialS : Config} {rank : Nat}
    (held : sim.related rank initialT initialS) :
    (Concurrent.FairDiverges (Entry.Scheduled.Step target) initialT.pool →
      Concurrent.FairDiverges (Entry.Scheduled.Step source) initialS.pool) ∧
    (∀ {schedule : List Nat} {last : Pool} {v : Source.Result},
      Concurrent.PoolSteps (Entry.Scheduled.Step target) initialT.pool schedule last →
      last.threads[0]? = some (.inr v) →
      ∃ sourceSchedule sourceLast w,
        Concurrent.PoolSteps (Entry.Scheduled.Step source) initialS.pool sourceSchedule sourceLast ∧
        sourceLast.threads[0]? = some (.inr w) ∧ world last.state sourceLast.state ∧ observe v w) ∧
    Concurrent.PoolSafe (Entry.Scheduled.Step target) initialT.pool := by
  have finite : AtAll target source world observe initialT.1 initialT.2 initialS.1 initialS.2 :=
    ⟨rank, bounded held⟩
  exact ⟨fair_divergence held, fun run result => singleton_return finite run result, singleton_safe finite⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent
