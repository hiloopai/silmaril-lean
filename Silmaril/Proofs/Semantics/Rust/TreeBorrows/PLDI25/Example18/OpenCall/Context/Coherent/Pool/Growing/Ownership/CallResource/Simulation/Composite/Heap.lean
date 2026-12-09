module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicHeap.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite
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
        Sparse.empty Sparse.empty := by
  imod (init (GF := GF) targetProgram sourceProgram scalar) with ⟨%names, world⟩
  imodintro
  iexists names
  iunfold WithPublicHeap
  iframe world
  exact PublicHeap.empty

/-- The admitted Iris heap yields the existing directional state relation
with equality-or-source-poison observations. The composite is retained. -/
theorem project_public_heap {names : Names}
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s : Sparse.State} :
    ⊢ WithPublicHeap (GF := GF) names targetProgram sourceProgram scalar maps t s -∗
      ⌜StateRel PublicScalar.Observation
        (CallResource.Simulation.heapletProjection s.blocks.layout maps.tags maps.target)
        (CallResource.Simulation.callProjection s.blocks.layout maps.calls) t s⌝ ∗
      WithPublicHeap names targetProgram sourceProgram scalar maps t s := by
  simp only [WithPublicHeap, Interp, CallResource.Simulation.World]
  iintro ⟨⟨programs, ⟨%state, calls, views⟩, publicCalls, taint⟩, #heap⟩
  ihave %erased := PublicHeap.project state $$ heap
  iframe %erased programs %state calls views publicCalls taint heap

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
      Fragment names.borrow.calls c ∅ ∗ TagView.Fragment names.borrow.tags tag .publicTag ∗ frame := by
  simp only [WithPublicHeap]
  iintro ⟨⟨world, #heap⟩, call, writer, #value, frame⟩
  imod (publish_scalar names project frame) $$ [$world $call $writer $value $frame] with
    ⟨world, call, #tag, #byte, frame⟩
  imodintro
  iframe world call tag frame
  iapply (PublicHeap.publish (loc := loc) (fun other apart privateAt =>
    (apart (CallResource.Simulation.Cleanup.writer_private_at privateAt)).elim)) $$ heap byte

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite
