module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined.Transfer
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined.FramedPath
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Guarded
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Defs

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example (done)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined (program start ready)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain (protector)
open Iris

private theorem append_run {a b c : Example18.Pool} {xs ys : List Nat}
    (first : Concurrent.PoolSteps (Entry.Scheduled.Step program) a xs b)
    (second : Concurrent.PoolSteps (Entry.Scheduled.Step program) b ys c) :
    Concurrent.PoolSteps (Entry.Scheduled.Step program) a (xs ++ ys) c := by
  induction first with
  | refl => exact second
  | cons step _ ih => exact .cons step (ih second)

theorem finite_return_refinement (GF : BundledGFunctors.{0, 0, 0})
    [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
    [Program.Resource GF] [CallResource.Public.Resource GF] [Taint.Resource GF]
    {schedule : List Nat} {last : Example18.Pool} {value : Source.Result}
    (run : Concurrent.PoolSteps (Entry.Scheduled.Step program) start schedule last)
    (returned : last.threads[0]? = some (.inr value)) :
    ∃ targetSuffix sourceCount,
      schedule = List.replicate 9 0 ++ targetSuffix ∧
      Concurrent.PoolSteps (Activation.Step Composite.WriteCopy.Example.Combined.OldProgram)
        ready targetSuffix last ∧
      Concurrent.PoolSteps (Activation.Step Composite.WriteCopy.Example.Combined.OldProgram)
        ready (List.replicate sourceCount 0) done ∧
      Concurrent.PoolSteps (Entry.Scheduled.Step program) ready (List.replicate sourceCount 0) done ∧
      Concurrent.PoolSteps (Entry.Scheduled.Step program) start (List.replicate (9 + sourceCount) 0) done ∧
      last = done ∧ value = .val [.integer 0] ∧
      Guarded.External.publicObservation value (.val [.integer 0]) ∧
      Source.StateWF last.state ∧ Source.StateWF done.state ∧
      CallResource.Public.Dead last.state done.state protector := by
  obtain ⟨suffix, scheduleEq, suffixRun⟩ := Entry.Scheduled.prefix_return entry_prefix run returned
  obtain ⟨targetRun, lastEq⟩ := restrict_returning_suffix suffixRun returned
  obtain ⟨_, onlyZero⟩ := Guarded.Adequacy.singleton_schedule (by rfl) targetRun
  obtain ⟨sourceEnd, ⟨count, sourceReplay⟩, sourceReturned, wfT, wfS, dead⟩ :=
    framed_replay GF framed_ready_safe (n := suffix.length) (onlyZero ▸ targetRun) returned
  have physicalReplay := lift_suffix sourceReplay
  obtain ⟨_, sourceEq⟩ := restrict_returning_suffix physicalReplay sourceReturned
  subst sourceEnd
  have whole := append_run reach_ready physicalReplay
  rw [List.replicate_append_replicate] at whole
  have valueEq : value = .val [.integer 0] :=
    Sum.inr.inj (Option.some.inj (returned.symm.trans (lastEq ▸ rfl)))
  refine ⟨suffix, count, scheduleEq, targetRun, sourceReplay, physicalReplay, whole,
    lastEq, valueEq, ?_, wfT, wfS, dead⟩
  rw [valueEq]
  exact ⟨Or.inl rfl, trivial⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined
