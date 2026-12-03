module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Physical
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Guarded

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup (callEntry writerPayload writerView)
open Iris Iris.BI Iris.Std.PartialMap

attribute [local instance] lexOrd

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain (address writerTag rootTag protector written protectedState protectedTags payload)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame (Let fillPool)
/-- Source safety quantifies over every schedule of the actual installed pool. -/
theorem source_safe :
    Concurrent.PoolSafe (Activation.Step (Program.denote table)) start :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.source_safe

/-- Dispatch, activate, discard the store's administrative poison, physically
copy through the writer, bind the observed scalar, and close before returning. -/
theorem physical_run :
    Concurrent.PoolSteps (Activation.Step (Program.denote table)) start [0, 0, 0, 0, 0, 0, 0] done :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.physical_run

variable {GF : BundledGFunctors.{0, 0, 0}} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
  [Program.Resource GF] [CallResource.Public.Resource GF] [Taint.Resource GF]

local bi (IProp GF)

/-- One guarded proof covers the actual installed dispatch, protected store,
publication handoff, contextual copy, EndCall and the public return. -/
theorem guarded_sequence (names : Composite.Names) :
    ⊢ simulation (GF := GF) names (position .ready start) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.guarded_sequence names

/-- The actual initialized protected writer and the installed tables own one
input to the guarded sequence, with the spare public-root fragment. -/
theorem initialized_sequence :
    ⊢ |==> ∃ names : Composite.Names,
      Input (Activation.Step (Program.denote table)) (world (GF := GF) names)
        (localResources names) (position .ready start) ∗
      simulation names (position .ready start) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.initialized_sequence

/-- Finite return refinement for the installed writer, public copy, and close.
The source suffix is eliminated from the same guarded simulation that starts at
the empty entry, and the endpoint is the physical close/public return. -/
theorem finite_return_refinement (GF : BundledGFunctors.{0, 0, 0})
    [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
    [Program.Resource GF] [CallResource.Public.Resource GF] [Taint.Resource GF]
    {schedule : List Nat} {last : Example18.Pool}
    (run : Concurrent.PoolSteps (Activation.Step (Program.denote table)) start schedule last)
    (returned : last.threads[0]? = some (.inr (.val [.integer 0]))) :
    ∃ sourceEnd,
      Replay (Activation.Step (Program.denote table)) 0 start sourceEnd ∧
      sourceEnd.threads[0]? = some (.inr (.val [.integer 0])) ∧
      Source.StateWF last.state ∧ Source.StateWF sourceEnd.state ∧
      CallResource.Public.Dead last.state sourceEnd.state protector :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.finite_return_refinement GF run returned

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example
