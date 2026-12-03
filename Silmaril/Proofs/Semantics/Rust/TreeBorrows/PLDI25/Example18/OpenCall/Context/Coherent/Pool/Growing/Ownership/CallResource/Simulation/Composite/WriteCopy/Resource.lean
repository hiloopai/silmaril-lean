module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Heap.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicHeap.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Overwrite.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy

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

variable {GF : BundledGFunctors} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
  [Program.Resource GF] [CallResource.Public.Resource GF] [Taint.Resource GF]

local bi (IProp GF)


private theorem control_to_read {kind : TagView.Kind} {t : Sparse.State}
    {loc : Location} {tag : Sparse.NumericTag} {v : Sparse.Scalar}
    (held : TagView.Mixed.Control kind t loc tag v) :
    TagView.Mixed.Control kind t loc tag v ReadReservedControl := by
  cases kind
  case reserved => exact read_reserved_of_strict held
  all_goals exact held

/-- Forget activation readiness while keeping the same authorities and public
heap. A live Reserved read view alone cannot be used for activation. -/
theorem as_read {names : Composite.Names} {target source : Program.Table} {scalar : OpenCall.ScalarRel}
    {maps : Maps} {t s : Sparse.State} :
    WithPublicHeap (GF := GF) names target source scalar maps t s ⊢
    WithReadPublicHeap names target source scalar maps t s := by
  simp only [WithReadPublicHeap, WithPublicHeap, Interp, World, TagView.Mixed.Views]
  iintro ⟨⟨programs, ⟨relation, calls, interpretation, tags, target, source⟩, publicCalls, taint⟩, heap⟩
  icases interpretation with %held
  have read : TagView.Mixed.Interpretation maps.tags maps.target maps.source t s ReadReservedControl :=
    { fresh := held.fresh
      target := ⟨held.target.kind, held.target.oneBlock, fun kind byte => control_to_read (held.target.control kind byte)⟩
      source := ⟨held.source.kind, held.source.oneBlock, fun kind byte => control_to_read (held.source.control kind byte)⟩
      domains := held.domains }
  iframe programs relation calls %read tags target source publicCalls taint heap

private theorem literal_store_public {program : OpenCall.Program} {t next : Sparse.State}
    {loc : Location} {tag : Sparse.NumericTag} {value : Int} {rest : Source.Expr} {out : Thread}
    (actual : Activation.Step program t
      (OpenCall.seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer value])) rest) out next) :
    CallResource.Public.Preserves t next ∧ ∀ other, other ≠ loc → next.heap other = t.heap other := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := Activation.literal_store_step_iff.mp actual
  exact ⟨⟨Nat.le_refl _, fun live => Or.inr live⟩, fun other apart => by simp [OpenCall.overwrite, apart]⟩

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
      PublicScalar.At names.borrow.tags names.publicCalls next back loc ∗ frame := by
  dsimp only
  iintro ⟨world, call, writer, kept, #value, frame⟩
  iunfold PublicFrame at kept
  icases kept with ⟨#tables, registry, taint, #oldHeap⟩
  isimp only [writerMaps] at registry taint oldHeap
  obtain ⟨liveT, outsideT⟩ := literal_store_public actualT
  obtain ⟨liveS, outsideS⟩ := literal_store_public actualS
  ihave registry := CallResource.Public.preserve liveT liveS $$ registry
  ihave taint := Taint.transport_at (.store actualS) $$ taint
  iunfold World at world
  icases world with ⟨%related, callWorld, views⟩
  dsimp only [writerMaps] at related
  isimp only [writerMaps] at callWorld views
  ihave activeInterp : Interp names target source scalar
      { base with
        tags := TagView.Mixed.activateKind base.tags tag
        calls := callEntry c (writerPayload tag entries)
        target := writerView tag loc (.integer vT)
        source := writerView tag loc (.integer vS) }
      next back $$ [callWorld views registry taint]
  · simp only [Interp, World]
    iframe tables %related callWorld views registry taint
  imod (Composite.publish_scalar names
    (maps := { base with tags := TagView.Mixed.activateKind base.tags tag }) (loc := loc) (tag := tag) (c := c)
    (entries := entries) (vt := .integer vT) (vs := .integer vS) project frame)
    $$ [$activeInterp $call $writer $value $frame] with ⟨published, call, #tag, #byte, frame⟩
  let maps := publishedMaps { base with tags := TagView.Mixed.activateKind base.tags tag } c tag
  have outsidePrivate (other : Location) (apart : other ≠ loc) :
      (heapletProjection s.blocks.layout base.tags (writerView tag loc oldT)).privateAt
        (callProjection s.blocks.layout (callEntry c (writerPayload tag entries))) other →
      (heapletProjection back.blocks.layout maps.tags maps.target).privateAt
        (callProjection back.blocks.layout maps.calls) other :=
    fun held => (apart (Cleanup.writer_private_at held)).elim
  ihave #heap : PublicHeap.Related names.borrow.tags names.publicCalls
      (heapletProjection back.blocks.layout maps.tags maps.target) (callProjection back.blocks.layout maps.calls)
      next back $$ []
  · iapply (PublicHeap.update (fun other => other = loc) related.heapDomain
      outsideT outsideS outsidePrivate) $$ oldHeap []
    imodintro
    iintro %other %inside
    obtain rfl := inside.1
    ileft
    iexact byte
  imodintro
  isimp only [maps, publishedMaps] at heap
  iunfold WithReadPublicHeap
  ihave readWorld := as_read (maps := maps) $$ [published]
  · simp only [WithPublicHeap, maps, publishedMaps]
    iframe published heap
  iunfold WithReadPublicHeap at readWorld
  isimp only [maps, publishedMaps] at readWorld
  simp only [publishedMaps]
  iframe readWorld call tag byte frame

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy
