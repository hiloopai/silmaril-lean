module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Returning.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Final

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Returning

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame

theorem final_bind_iff {i : Nat} {next : Example18.Pool} :
    Concurrent.PoolStep (Entry.Scheduled.Step (Program.denote table))
      (fillPool [callerFrame] 0 done) i next ↔ i = 0 ∧ next = done :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.final_bind_iff

theorem framed_done_return {schedule : List Nat} {last : Example18.Pool}
    {value : Source.Result}
    (run : Concurrent.PoolSteps (Entry.Scheduled.Step (Program.denote table))
      (fillPool [callerFrame] 0 done) schedule last)
    (returned : last.threads[0]? = some (.inr value)) :
    schedule = [0] ∧ last = done ∧ value = .val [.integer 0] :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.framed_done_return run returned

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Returning
