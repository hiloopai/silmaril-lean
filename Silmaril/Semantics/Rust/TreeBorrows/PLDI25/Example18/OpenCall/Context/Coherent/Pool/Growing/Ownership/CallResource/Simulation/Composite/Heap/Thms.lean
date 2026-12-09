module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Heap

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite

open Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource (Fragment)
open Iris Iris.BI

attribute [local instance] lexOrd

variable {GF : BundledGFunctors} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
  [CallResource.Simulation.Program.Resource GF] [CallResource.Public.Resource GF] [Taint.Resource GF]
local bi (IProp GF)

/-- Initialize the stronger slice on the two actual empty entry heaps. -/
theorem init_public_heap (targetProgram sourceProgram : CallResource.Simulation.Program.Table)
    (scalar : OpenCall.ScalarRel) :
    ⊢ |==> ∃ names : Names,
      WithPublicHeap (GF := GF) names targetProgram sourceProgram scalar Maps.empty
        Sparse.empty Sparse.empty :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.init_public_heap targetProgram sourceProgram scalar

/-- The admitted Iris heap yields the existing directional state relation
with equality-or-source-poison observations. The composite is retained. -/
theorem project_public_heap {names : Names}
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s : Sparse.State} :
    ⊢ WithPublicHeap (GF := GF) names targetProgram sourceProgram scalar maps t s -∗
      ⌜StateRel PublicScalar.Observation
        (CallResource.Simulation.heapletProjection s.blocks.layout maps.tags maps.target)
        (CallResource.Simulation.callProjection s.blocks.layout maps.calls) t s⌝ ∗
      WithPublicHeap names targetProgram sourceProgram scalar maps t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.project_public_heap

/-- Publish the selected active byte and restore the entire Iris heap. The
only private witness that can be lost belongs to the represented writer's
byte. The physical heaps may contain other public locations. -/
theorem publish_heap (names : Names) {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {loc : Location}
    {tag : Sparse.NumericTag} {c : CallId} {entries : CallResource.ProtectionMap}
    {t s : Sparse.State} {vt vs : Sparse.Scalar}
    (project : PublicScalar.Observation vt vs → scalar vt vs) (frame : IProp GF) :
    ⊢ WithPublicHeap names targetProgram sourceProgram scalar
        { maps with
          calls := CallResource.Simulation.Cleanup.callEntry c (CallResource.Simulation.Cleanup.writerPayload tag entries)
          target := CallResource.Simulation.Cleanup.writerView tag loc vt
          source := CallResource.Simulation.Cleanup.writerView tag loc vs } t s ∗
      Fragment names.borrow.calls c (CallResource.Simulation.Cleanup.writerPayload tag entries) ∗
      CallResource.Simulation.Writer names.borrow .active loc tag vt vs ∗
      PublicScalar.Related names.borrow.tags names.publicCalls vt vs ∗ frame ==∗
      WithPublicHeap names targetProgram sourceProgram scalar
        { maps with
          calls := CallResource.Simulation.Cleanup.callEntry c ∅
          tags := Iris.Std.insert maps.tags tag .publicTag
          target := ∅
          source := ∅ } t s ∗
      Fragment names.borrow.calls c ∅ ∗ TagView.Fragment names.borrow.tags tag .publicTag ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.publish_heap names project frame

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite
