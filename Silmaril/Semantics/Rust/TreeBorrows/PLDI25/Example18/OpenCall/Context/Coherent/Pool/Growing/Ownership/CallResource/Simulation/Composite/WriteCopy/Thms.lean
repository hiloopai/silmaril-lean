module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Resource

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup (callEntry writerPayload writerView)
open Iris Iris.BI Iris.Std.PartialMap

attribute [local instance] lexOrd

variable {GF : BundledGFunctors} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
  [Program.Resource GF] [CallResource.Public.Resource GF] [Taint.Resource GF]

local bi (IProp GF)

/-- Forget activation readiness while keeping the same authorities and public
heap. A live Reserved read view alone cannot be used for activation. -/
theorem as_read {names : Composite.Names} {target source : Program.Table} {scalar : OpenCall.ScalarRel}
    {maps : Maps} {t s : Sparse.State} :
    WithPublicHeap (GF := GF) names target source scalar maps t s ⊢
    WithReadPublicHeap names target source scalar maps t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.as_read

/-- Handoff from the actual paired store. The post-store borrow world carries
the active writer. Reindex the registries and the old resource-valued heap
with the physical effects, then publish the related written byte. -/
theorem publish_after_store (names : Composite.Names)
    {target source : Program.Table} {scalar : OpenCall.ScalarRel}
    {base : Maps} {c : CallId} {entries : CallResource.ProtectionMap}
    {loc : Location} {tag : Sparse.NumericTag} {oldT oldS : Sparse.Scalar}
    {vT vS : Int} {t s next back : Sparse.State} {tailT tailS : Source.Expr} {outT outS : Thread}
    (actualT : Activation.Step (Program.denote target) t
      (OpenCall.seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer vT])) tailT) outT next)
    (actualS : Activation.Step (Program.denote source) s
      (OpenCall.seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer vS])) tailS) outS back)
    (project : PublicScalar.Observation (.integer vT) (.integer vS) → scalar (.integer vT) (.integer vS))
    (frame : IProp GF) :
    let prior := writerMaps base c entries tag loc oldT oldS
    let active := writerMaps { base with tags := TagView.Mixed.activateKind base.tags tag } c entries tag loc (.integer vT) (.integer vS)
    let after := publishedMaps { base with tags := TagView.Mixed.activateKind base.tags tag } c tag;
    ⊢ World names.borrow scalar active.calls active.tags active.target active.source next back ∗
      CallResource.Fragment names.borrow.calls c (writerPayload tag entries) ∗
      Writer names.borrow .active loc tag (.integer vT) (.integer vS) ∗
      PublicFrame names target source prior t s ∗
      PublicScalar.Related names.borrow.tags names.publicCalls (.integer vT) (.integer vS) ∗ frame ==∗
      WithReadPublicHeap names target source scalar after next back ∗
      CallResource.Fragment names.borrow.calls c ∅ ∗ TagView.Fragment names.borrow.tags tag .publicTag ∗
      PublicScalar.At names.borrow.tags names.publicCalls next back loc ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.publish_after_store names actualT actualS project frame

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy
