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

import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd.Thms

import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicScalar.Thms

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
with the physical effects, then publish the related written byte while
retaining the full strong call fragment. -/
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
    let after := publishedMaps { base with tags := TagView.Mixed.activateKind base.tags tag } c (writerPayload tag entries) tag;
    ⊢ World names.borrow scalar active.calls active.tags active.target active.source next back ∗
      CallResource.Fragment names.borrow.calls c (writerPayload tag entries) ∗
      Writer names.borrow .active loc tag (.integer vT) (.integer vS) ∗
      PublicFrame names target source prior t s ∗
      PublicScalar.Related names.borrow.tags names.publicCalls (.integer vT) (.integer vS) ∗ frame ==∗
      WithReadPublicHeap names target source scalar after next back ∗
      CallResource.Fragment names.borrow.calls c (writerPayload tag entries) ∗ TagView.Fragment names.borrow.tags tag .publicTag ∗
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
  ihave activeWorld : World names.borrow scalar (callEntry c (writerPayload tag entries))
      (TagView.Mixed.activateKind base.tags tag) (writerView tag loc (.integer vT))
      (writerView tag loc (.integer vS)) next back $$ [callWorld views]
  · simp only [World]
    iframe %related callWorld views
  ihave %observation := PublicScalar.observe $$ value
  imod (Cleanup.publish_observed_keep names.borrow (loc := loc)
    (tag := tag) (c := c) (entries := entries) (project observation) frame)
    $$ [$activeWorld $call $writer $frame] with ⟨published, call, #tag, frame, %lookups⟩
  ihave #byte := PublicScalar.at_of_lookup lookups.1 lookups.2 $$ value
  iunfold Cleanup.PublicWorld at published
  let maps := publishedMaps { base with tags := TagView.Mixed.activateKind base.tags tag } c (writerPayload tag entries) tag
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
  ihave readWorld := as_read (maps := maps) $$ [published registry taint]
  · simp only [WithPublicHeap, Interp, maps, publishedMaps]
    iframe tables published registry taint heap
  iunfold WithReadPublicHeap at readWorld
  isimp only [maps, publishedMaps] at readWorld
  simp only [publishedMaps]
  iframe readWorld call tag byte frame

open ProtectorEnd (EndPlan ActivatedExit)

/-- Close a published singleton call with its exact (possibly nonempty) payload.
The physical snapshot still runs with the old protector. With no represented
views, removing the payload cannot erase a private-location witness. The
block-stable slice supplies both post-close WF proofs. -/
theorem end_published_call (names : Composite.Names)
    {target source : Program.Table} {scalar : OpenCall.ScalarRel}
    {maps : Maps} {t s : Sparse.State} {c : CallId} {payload : CallResource.Payload}
    {plan : EndPlan} {writer : Block → Int → Option Tag}
    (singleton : maps.calls = callEntry c payload)
    (noTargetViews : maps.target = ∅) (noSourceViews : maps.source = ∅)
    (cover : plan.Covers s.blocks c)
    (shape : ∀ b tree, s.blocks b = some tree → ∀ off,
      ActivatedExit (tree.map (Sparse.Item.project off)) s.calls c (writer b off))
    (stableT : ProtectorEnd.accessAll t.blocks t.calls c plan = some t.blocks)
    (stableS : ProtectorEnd.accessAll s.blocks s.calls c plan = some s.blocks)
    (wfT : Source.StateWF t) (wfS : Source.StateWF s) (frame : IProp GF) :
    ⊢ WithReadPublicHeap names target source scalar maps t s ∗
      CallResource.Fragment names.borrow.calls c payload ∗ frame ==∗
      ⌜∃ next, SuffixStep t (exit c) (.inl afterExit) next⌝ ∗
      (∀ next : Sparse.State, ∀ out : Thread, ⌜SuffixStep t (exit c) out next⌝ -∗ |==>
        ∃ back : Sparse.State,
          ⌜out = .inl afterExit ∧ SuffixStep s (exit c) (.inl afterExit) back ∧
            CallResource.Public.Dead next back c ∧ Source.StateWF next ∧ Source.StateWF back ∧
            next.nextTag = t.nextTag ∧ back.nextTag = s.nextTag ∧
            next.nextCall = t.nextCall ∧ back.nextCall = s.nextCall⌝ ∗
          WithReadPublicHeap names target source scalar { maps with calls := ∅ } next back ∗ frame) := by
  simp only [WithReadPublicHeap, WithPublicHeap, Interp, singleton, noTargetViews, noSourceViews]
  iintro ⟨⟨⟨#tables, world, registry, taint⟩, #heap⟩, call, frame⟩
  iunfold World at world
  icases world with ⟨%related, callWorld, views⟩
  have coverT : plan.Covers t.blocks c := ProtectorEnd.target_covers related.blocks cover shape
  have release (next back : Sparse.State)
      (_ : SuffixStep t (exit c) (.inl afterExit) next)
      (_ : SuffixStep s (exit c) (.inl afterExit) back) :
      ⊢ CallResource.Fragment (GF := GF) names.borrow.calls c payload ==∗
        CallResource.Fragment names.borrow.calls c payload ∗ iprop(True) := by
    iintro full
    imodintro
    iframe full
  have close := Cleanup.close_payload_with names.borrow (scalar := scalar) (kinds := maps.tags)
    (reservedAt := ReadReservedControl) cover shape
    (CallResource.Fragment (GF := GF) names.borrow.calls c payload) (fun _ _ => iprop(True)) release
  imod close $$ [callWorld views call] with ⟨%progress, handler⟩
  · simp only [World]
    iframe %related callWorld views call
  imodintro
  isplitr
  · exact pure_intro progress
  iintro %next %out %actual
  imod handler $$ %next %out %actual with ⟨%back, %matched, borrow, _⟩
  obtain ⟨outEq, sourceStep, deadT, deadS, heapT, heapS⟩ := matched
  have effectsT := exit_effect actual
  have effectsS := exit_effect sourceStep
  obtain ⟨_, _, _, liveT, _⟩ := step_exit_iff.mp (suffix_step_exit_iff.mp actual)
  obtain ⟨_, _, _, liveS, _⟩ := step_exit_iff.mp (suffix_step_exit_iff.mp sourceStep)
  have dead : CallResource.Public.Dead next back c := by
    exact ⟨deadT, deadS, effectsT.2.2.2.1.symm ▸ wfT.metadata.callsFresh _ liveT,
      effectsS.2.2.2.1.symm ▸ wfS.metadata.callsFresh _ liveS⟩
  have nextWF := exit_preserves_stable_wf wfT actual (exit_preserves_blocks coverT stableT actual)
  have backWF := exit_preserves_stable_wf wfS sourceStep (exit_preserves_blocks cover stableS sourceStep)
  have preserve {a b : Sparse.State} (counters : b.nextCall = a.nextCall)
      (calls : b.calls = a.calls.filter (· != c)) : CallResource.Public.Preserves a b := by
    refine ⟨by rw [counters]; exact Nat.le_refl _, ?_⟩
    intro cid h
    rw [calls] at h
    exact .inr (List.mem_filter.mp h).1
  ihave registry := CallResource.Public.preserve (preserve effectsT.2.2.2.1 effectsT.2.2.2.2)
    (preserve effectsS.2.2.2.1 effectsS.2.2.2.2) $$ registry
  ihave taint := Taint.transport_at (.close (suffix_step_exit_iff.mp sourceStep) shape) $$ taint
  have domain (loc : Location) : (back.heap loc).isSome = (next.heap loc).isSome := by
    rw [heapT, heapS]
    exact related.heapDomain loc
  ihave #publicHeap : PublicHeap.Related names.borrow.tags names.publicCalls
      (heapletProjection back.blocks.layout maps.tags ∅) (callProjection back.blocks.layout ∅) next back $$ []
  · iapply (PublicHeap.update (fun _ => False) domain
      (fun loc _ => congrFun heapT loc) (fun loc _ => congrFun heapS loc)
      (fun _ _ privateAt => (Cleanup.no_private_empty privateAt).elim)) $$ heap []
    imodintro
    iintro %loc %impossible
    exact impossible.1.elim
  iunfold Cleanup.PublicWorld at borrow
  ihave closed := as_read (maps := { maps with calls := ∅ }) $$ [borrow registry taint]
  · simp only [WithPublicHeap, Interp, noTargetViews, noSourceViews]
    iframe tables borrow registry taint publicHeap
  imodintro
  iexists back
  isimp only [WithReadPublicHeap, WithPublicHeap, Interp, noTargetViews, noSourceViews] at closed
  iframe closed frame
  exact pure_intro ⟨outEq, sourceStep, dead, nextWF, backWF, effectsT.2.2.1,
    effectsS.2.2.1, effectsT.2.2.2.1, effectsS.2.2.2.1⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy
