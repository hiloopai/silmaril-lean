module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined.Transfer
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined.Return
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined

open Example18
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example (done)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain (protector)
open Iris

/-- Every returning physical schedule of this installed empty-main program
hands off after nine selections. The actual remaining selections drive the
caller-framed guarded Iris simulation, including the final caller bind. Its
extracted source replay transfers to the installed source with the same
suffix count and endpoint, and composes with the source's physical prologue. -/
theorem finite_return_refinement (GF : BundledGFunctors.{0, 0, 0})
    [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
    [Program.Resource GF] [CallResource.Public.Resource GF] [Taint.Resource GF]
    {schedule : List Nat} {last : Example18.Pool} {value : Source.Result}
    (run : Concurrent.PoolSteps (Entry.Scheduled.Step program) start schedule last)
    (returned : last.threads[0]? = some (.inr value)) :
    ∃ targetSuffix sourceCount,
      schedule = List.replicate 9 0 ++ targetSuffix ∧
      Concurrent.PoolSteps (Activation.Step OldProgram) ready targetSuffix last ∧
      Concurrent.PoolSteps (Activation.Step OldProgram) ready (List.replicate sourceCount 0) done ∧
      Concurrent.PoolSteps (Entry.Scheduled.Step program) ready (List.replicate sourceCount 0) done ∧
      Concurrent.PoolSteps (Entry.Scheduled.Step program) start (List.replicate (9 + sourceCount) 0) done ∧
      last = done ∧ value = .val [.integer 0] ∧
      Guarded.External.publicObservation value (.val [.integer 0]) ∧
      Source.StateWF last.state ∧ Source.StateWF done.state ∧
      CallResource.Public.Dead last.state done.state protector :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined.finite_return_refinement GF run returned

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined
