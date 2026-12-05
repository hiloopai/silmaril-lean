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
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame (Let fillPool Canonical)
/-- Source safety quantifies over every schedule of the actual installed pool. -/
theorem source_safe :
    Concurrent.PoolSafe (Activation.Step (Program.denote table)) start :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.source_safe

/-- A scheduled step from the caller-framed active slot lowers to the
underlying Activation step while the selected inner expression is running. -/
theorem framed_active_step {p q : Example18.Pool} {i : Nat} {inner : Source.Expr}
    (single : p.threads.length = 1)
    (found : p.threads[0]? = some (.inl inner))
    (canonical : Canonical p 0)
    (safe : Concurrent.PoolSafe (Activation.Step (Program.denote table)) p)
    (step : Concurrent.PoolStep (Entry.Scheduled.Step (Program.denote table))
      (fillPool [callerFrame] 0 p) i q) :
    ∃ r, Concurrent.PoolStep (Activation.Step (Program.denote table)) p 0 r ∧
      q = fillPool [callerFrame] 0 r :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.framed_active_step single found canonical safe step

/-- The first actual scheduled step from EmptyMain's ready pool lowers through
the caller frame at the initialized pointer handoff. -/
theorem ready_framed_active_step {q : Example18.Pool} {i : Nat}
    (step : Concurrent.PoolStep (Entry.Scheduled.Step (Program.denote table))
      Guarded.EmptyMain.ready i q) :
    ∃ r, Concurrent.PoolStep (Activation.Step (Program.denote table)) pointerStart 0 r ∧
      q = fillPool [callerFrame] 0 r :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.ready_framed_active_step step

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

/-- The guarded writer/copy/EndCall simulation transported through the actual
caller frame holding the public pointer returned by `f`. -/
theorem framed_pointer_sequence (names : Composite.Names) :
    ⊢ Sim (Activation.Step (Program.denote table)) (Activation.Step (Program.denote table))
      (world names) (localResources names) (framedPost names)
      (framedPosition .ready pointerStart) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.framed_pointer_sequence names

/-- Actual scheduled suffixes at the initialized pointer handoff are exactly
the Activation suffixes consumed by the framed Iris simulation. -/
theorem scheduled_pointer_suffix_iff {schedule : List Nat} {last : Example18.Pool} :
    Concurrent.PoolSteps (Entry.Scheduled.Step (Program.denote table)) pointerStart schedule last ↔
      Concurrent.PoolSteps (Activation.Step (Program.denote table)) pointerStart schedule last :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.scheduled_pointer_suffix_iff

/-- The ready pool is the caller-frame fill of the pointer-call singleton. -/
theorem ready_eq_framed_pointer :
    Guarded.EmptyMain.ready = fillPool [callerFrame] 0 pointerStart :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.empty_ready_framed

/-- A concrete Activation replay through the installed write-copy suffix lifts
to the actual caller-framed pool. -/
theorem framed_pointer_physical_run :
    Concurrent.PoolSteps (Activation.Step (Program.denote table))
      (fillPool [callerFrame] 0 pointerStart) [0, 0, 0, 0, 0, 0, 0]
      (fillPool [callerFrame] 0 done) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.framed_pointer_physical_run

/-- Finite return refinement for the installed writer, public copy, and close.
The observed target value is quantified and the guarded postcondition derives
that it is the literal zero. The source suffix comes from the same simulation,
with both endpoint WFs and dead-protector evidence. The input pool is the
initialized singleton handoff used by the guarded Iris proof. -/
theorem finite_return_refinement (GF : BundledGFunctors.{0, 0, 0})
    [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
    [Program.Resource GF] [CallResource.Public.Resource GF] [Taint.Resource GF]
    {schedule : List Nat} {last : Example18.Pool} {value : Source.Result}
    (run : Concurrent.PoolSteps (Activation.Step (Program.denote table)) start schedule last)
    (returned : last.threads[0]? = some (.inr value)) :
    ∃ sourceEnd,
      Replay (Activation.Step (Program.denote table)) 0 start sourceEnd ∧
      sourceEnd.threads[0]? = some (.inr (.val [.integer 0])) ∧
      Source.StateWF last.state ∧ Source.StateWF sourceEnd.state ∧
      CallResource.Public.Dead last.state sourceEnd.state protector :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.finite_return_refinement GF run returned

/-- The checked seven-selection singleton schedule is a nonvacuous instance of
the same guarded finite extraction. -/
theorem finite_sample (GF : BundledGFunctors.{0, 0, 0})
    [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
    [Program.Resource GF] [CallResource.Public.Resource GF] [Taint.Resource GF] :
    ∃ sourceEnd,
      Replay (Activation.Step (Program.denote table)) 0 start sourceEnd ∧
      sourceEnd.threads[0]? = some (.inr (.val [.integer 0])) ∧
      Source.StateWF done.state ∧ Source.StateWF sourceEnd.state ∧
      CallResource.Public.Dead done.state sourceEnd.state protector := by
  exact finite_return_refinement GF physical_run (by rfl)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example
