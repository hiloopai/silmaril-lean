module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Allocation.Physical
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicHeap.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicScalar.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Allocation

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation (World heapletProjection callProjection)
open Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Iris Iris.BI Iris.Std.PartialMap
open Entry.Allocation (cell withCell)

attribute [local instance] lexOrd

variable {GF : BundledGFunctors} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
  [CallResource.Simulation.Program.Resource GF] [CallResource.Public.Resource GF] [Taint.Resource GF]
local bi (IProp GF)

omit [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
  [CallResource.Simulation.Program.Resource GF] [CallResource.Public.Resource GF] in
private theorem taint_cell_value {name : GName} {table : Taint.Table} {st : Sparse.State} {b : Block}
    (value : Sparse.Scalar) :
    Taint.InterpAt (GF := GF) name table (withCell st b .poison) ⊢
      Taint.InterpAt name table (withCell st b value) := by
  simp only [Taint.InterpAt, Taint.Disabled, withCell]
  exact .rfl

private theorem restore_cell (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s : Sparse.State}
    {b : Block} {vt vs : Sparse.Scalar}
    (fresh : Entry.Allocation.FreshBlock t.heap b) (vacant : t.blocks b = none)
    (project : PublicScalar.Observation vt vs → scalar vt vs) (frame : IProp GF) :
    ⊢ WithPublicHeap names targetProgram sourceProgram scalar maps t s ∗
        PublicScalar.Related names.borrow.tags names.publicCalls vt vs ∗ frame ==∗
      ⌜Entry.Allocation.Head (CallResource.Simulation.Program.denote sourceProgram)
        (.alloc 1) s (.place (cell t b)) (withCell s b .poison) []⌝ ∗
      WithPublicHeap names targetProgram sourceProgram scalar
        { maps with tags := Iris.Std.insert maps.tags t.nextTag .publicTag }
        (withCell t b vt) (withCell s b vs) ∗
      TagView.Fragment names.borrow.tags t.nextTag .publicTag ∗ frame := by
  simp only [WithPublicHeap, Interp, World, CallResource.World, TagView.Mixed.Views]
  iintro ⟨⟨⟨#programs, ⟨%state, ⟨%calls, callAuth⟩, ⟨%views, tagAuth, targetAuth, sourceAuth⟩⟩,
    publicCalls, taint⟩, #heap⟩, #scalarRel, frame⟩
  have emptySource := source_vacant state.blocks vacant
  have sourceFresh := Entry.Allocation.fresh_transfer (fun loc => (state.heapDomain loc).symm) fresh
  have sourceStep : Entry.Allocation.Head (CallResource.Simulation.Program.denote sourceProgram)
      (.alloc 1) s (.place (cell s b)) (withCell s b .poison) [] := .alloc sourceFresh emptySource
  have commonPlace : cell s b = cell t b := by simp [cell, state.nextTag]
  have missing : get? maps.tags t.nextTag = none := by
    cases atTag : get? maps.tags t.nextTag with
    | none => rfl
    | some kind => exact ((Nat.lt_irrefl _) (views.fresh atTag).1).elim
  ihave %observation := PublicScalar.observe $$ scalarRel
  have related' := state_after_alloc (b := b) (vt := vt) (vs := vs) emptySource fresh calls.2
    (fun found => (views.fresh found).2) state (project observation)
  have views' := views_after_alloc (vt := vt) (vs := vs) vacant emptySource state.nextTag views
  have calls' : CallResource.Interprets maps.calls (withCell t b vt) ∧
      CallResource.Interprets maps.calls (withCell s b vs) :=
    ⟨calls_after_alloc vacant calls.1, calls_after_alloc emptySource calls.2⟩
  have targetPublic : CallResource.Public.Preserves t (withCell t b vt) :=
    ⟨Nat.le_refl _, Or.inr⟩
  have sourcePublic : CallResource.Public.Preserves s (withCell s b vs) :=
    ⟨Nat.le_refl _, Or.inr⟩
  ihave publicCalls := CallResource.Public.preserve targetPublic sourcePublic $$ publicCalls
  ihave taint := Taint.transport_at (.alloc sourceStep) $$ taint
  ihave taint := taint_cell_value vs $$ taint
  have restoreHeap := PublicHeap.update (GF := GF) (tags := names.borrow.tags) (publicCalls := names.publicCalls)
    (view := heapletProjection s.blocks.layout maps.tags maps.target)
    (owners := callProjection s.blocks.layout maps.calls)
    (view' := heapletProjection (withCell s b vs).blocks.layout
      (Iris.Std.insert maps.tags s.nextTag .publicTag) maps.target)
    (owners' := callProjection (withCell s b vs).blocks.layout maps.calls)
    (fun loc => loc.1 = b) related'.heapDomain
    (fun _ away => Entry.Allocation.cell_heap_other away) (fun _ away => Entry.Allocation.cell_heap_other away)
    (fun _ away => private_after_alloc away emptySource calls.2 (fun found => (views.fresh found).2))
  ihave #allocatedByte : PublicScalar.At names.borrow.tags names.publicCalls
      (withCell t b vt) (withCell s b vs) (b, 0) $$ []
  · have target : (withCell t b vt).heap (b, 0) = some vt := by simp [withCell]
    have source : (withCell s b vs).heap (b, 0) = some vs := by simp [withCell]
    iapply (PublicScalar.at_of_lookup target source) $$ scalarRel
  ihave #changed : iprop(□ ∀ loc : Location,
      ⌜loc.1 = b ∧ ((withCell t b vt).heap loc).isSome = true⌝ -∗
      PublicScalar.At names.borrow.tags names.publicCalls (withCell t b vt) (withCell s b vs) loc ∨
        ⌜(heapletProjection (withCell s b vs).blocks.layout
          (Iris.Std.insert maps.tags s.nextTag .publicTag) maps.target).privateAt
          (callProjection (withCell s b vs).blocks.layout maps.calls) loc⌝) $$ []
  · imodintro
    iintro %loc %present
    have same := cell_present fresh present.1 present.2
    subst loc
    ileft
    iexact allocatedByte
  ihave #nextHeap := restoreHeap $$ heap changed
  imod (TagView.insert (next := .publicTag) missing frame) $$ [$tagAuth $frame] with
    ⟨tagAuth, #root, frame⟩
  rw [state.nextTag] at related' views'
  isimp only [state.nextTag] at nextHeap
  imodintro
  iframe programs %related' %calls' %views' callAuth tagAuth targetAuth sourceAuth publicCalls taint nextHeap root frame
  exact pure_intro (commonPlace ▸ sourceStep)

/-- Restore the composite after any actual target scalar allocation.
The related source selects the same fresh address and numeric root tag. -/
theorem alloc_public (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s next : Sparse.State} {place : Sparse.Place}
    (actual : Entry.Allocation.Head (CallResource.Simulation.Program.denote targetProgram)
      (.alloc 1) t (.place place) next [])
    (poison : scalar .poison .poison) (frame : IProp GF) :
    ⊢ WithPublicHeap names targetProgram sourceProgram scalar maps t s ∗ frame ==∗
      ∃ back : Sparse.State,
        ⌜Entry.Allocation.Head (CallResource.Simulation.Program.denote sourceProgram)
          (.alloc 1) s (.place place) back []⌝ ∗
        WithPublicHeap names targetProgram sourceProgram scalar
          { maps with tags := Iris.Std.insert maps.tags place.tag .publicTag } next back ∗
        TagView.Fragment names.borrow.tags place.tag .publicTag ∗ frame := by
  obtain ⟨b, fresh, vacant, same, rfl⟩ := alloc_effect actual
  cases Expr.place.inj same
  iintro ⟨world, frame⟩
  have restore := restore_cell (GF := GF) names (maps := maps) (s := s) (vt := .poison) (vs := .poison) fresh vacant
    (fun _ => poison) frame (targetProgram := targetProgram) (sourceProgram := sourceProgram)
  ihave #value : PublicScalar.Related names.borrow.tags names.publicCalls .poison .poison $$ []
  · simp [PublicScalar.Related, PublicScalar.withCalls]
    exact pure_intro True.intro
  imod restore $$ [$world $value $frame] with ⟨%step, world, #root, frame⟩
  imodintro
  iexists (withCell s b .poison)
  simp only [cell]
  iframe world root frame
  exact pure_intro step

/-- Restore the composite through allocation and the checked initializing
stores to the new roots. The initial scalars carry their public resources. -/
theorem alloc_public_initialized (names : Names)
    {targetProgram sourceProgram : CallResource.Simulation.Program.Table}
    {scalar : OpenCall.ScalarRel} {maps : Maps} {t s : Sparse.State}
    {b : Block} {vt vs : Sparse.Scalar}
    (actual : Entry.Allocation.Head (CallResource.Simulation.Program.denote targetProgram)
      (.alloc 1) t (.place (cell t b)) (withCell t b .poison) [])
    (project : PublicScalar.Observation vt vs → scalar vt vs) (frame : IProp GF) :
    ⊢ WithPublicHeap names targetProgram sourceProgram scalar maps t s ∗
        PublicScalar.Related names.borrow.tags names.publicCalls vt vs ∗ frame ==∗
      ⌜Entry.Allocation.Head (CallResource.Simulation.Program.denote sourceProgram)
          (.alloc 1) s (.place (cell t b)) (withCell s b .poison) [] ∧
        Entry.Allocation.Head (CallResource.Simulation.Program.denote targetProgram)
          (.write (.place (cell t b)) (.val [vt])) (withCell t b .poison)
          (.val [.poison]) (withCell t b vt) [] ∧
        Entry.Allocation.Head (CallResource.Simulation.Program.denote sourceProgram)
          (.write (.place (cell t b)) (.val [vs])) (withCell s b .poison)
          (.val [.poison]) (withCell s b vs) []⌝ ∗
      WithPublicHeap names targetProgram sourceProgram scalar
        { maps with tags := Iris.Std.insert maps.tags t.nextTag .publicTag }
        (withCell t b vt) (withCell s b vs) ∗
      TagView.Fragment names.borrow.tags t.nextTag .publicTag ∗ frame := by
  obtain ⟨block, fresh, vacant, same, _⟩ := alloc_effect actual
  have eq : b = block := congrArg (fun place : Sparse.Place => place.location.1) (Expr.place.inj same)
  subst block
  iintro resources
  have restore := restore_cell (GF := GF) (targetProgram := targetProgram)
    (sourceProgram := sourceProgram) names (maps := maps) (s := s) fresh vacant project frame
  imod restore $$ resources with ⟨%sourceAlloc, world, #root, frame⟩
  obtain ⟨other, _, _, samePlace, _⟩ := alloc_effect sourceAlloc
  have sameCell := Expr.place.inj samePlace
  have sameBlock : b = other := congrArg (fun place : Sparse.Place => place.location.1) sameCell
  subst other
  have sourceWrite := Entry.Allocation.write_cell
    (program := CallResource.Simulation.Program.denote sourceProgram) (s := s) (b := b) .poison vs
  rw [← sameCell] at sourceWrite
  imodintro
  iframe world root frame
  exact pure_intro ⟨sourceAlloc, Entry.Allocation.write_cell .poison vt, sourceWrite⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Allocation
