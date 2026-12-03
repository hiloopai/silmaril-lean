module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Selected.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicHeap.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicScalar.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sparse.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example
open Iris Iris.Algebra Iris.BI Iris.Std.PartialMap

attribute [local instance] lexOrd

theorem trees_differ : (state true).blocks 1 ≠ (state false).blocks 1 := by
  intro eq
  have entries := congrArg (fun blocks : Option Sparse.Tree =>
    blocks.bind (fun items => items[1]?.bind (fun i => i.entries 0))) eq
  cases (show some (⟨.initialized, .reserved true⟩ : LazyPermission) =
    some ⟨.initialized, .reserved false⟩ from entries)

private theorem tree_related :
    ProtectedWrite.SparseTreeEqual [0] .forwards (tree true) (tree false) := by
  intro off
  refine ⟨rfl, ?_⟩
  intro a am b bm tag
  simp only [tree, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, _root_.or_false] at am bm
  rcases am with rfl | rfl <;> rcases bm with rfl | rfl
  · exact ⟨rfl, .refl _⟩
  · cases tag
  · cases tag
  · refine ⟨rfl, ?_⟩
    by_cases inRange : off = 0 ∨ off = 1
    · simpa [Sparse.Item.project, Sparse.Item.effective, Sparse.ItemInfo.path, child, inRange] using
        (ProtectedWrite.PermEqUpTo.postProtector (calls := [0])
          (left := (tree true).map (Sparse.Item.project off))
          (right := (tree false).map (Sparse.Item.project off))
          (tag := [0, 1]) (protector := none) (direction := .forwards)
          .initialized true false rfl)
    · simp [Sparse.Item.project, Sparse.Item.effective, child, inRange]
      exact .refl _

private theorem block_rel : ProtectorEnd.BlocksEqual [0] (state true).blocks (state false).blocks := by
  intro b
  by_cases first : b = 1
  · subst b
    exact tree_related
  · by_cases other : b = 2
    · subst b
      intro off
      refine ⟨rfl, ?_⟩
      intro a am b bm _
      have ea : a = (Entry.Allocation.root 2).project off := by simpa using am
      have eb : b = (Entry.Allocation.root 2).project off := by simpa using bm
      subst a b
      exact ⟨rfl, .refl _⟩
    · simp [state, first, other, ProtectorEnd.BlockEqual]

private theorem covered {off : Int} (inside : off ∈ place.offsets) : off = 0 ∨ off = 1 := by
  simpa [place, Sparse.Place.offsets, List.range_succ] using inside

private theorem stable : Materialized place [0] (tree true) := by
  intro item member off inside
  have inRange := covered inside
  simp only [tree, List.mem_cons, List.not_mem_nil, _root_.or_false] at member
  rcases member with rfl | rfl
  · exact ⟨⟨.initialized, .active⟩, by simp [root, inRange],
      by simp [root, Sparse.Item.readAt, Sparse.Item.effective, inRange]; rfl⟩
  · exact ⟨⟨.initialized, .reserved true⟩, by simp [child, inRange],
      by simp [child, Sparse.Item.readAt, Sparse.Item.effective, inRange]; rfl⟩

private theorem entries : ReadEntries place [0] (tree true) (tree false) := by
  intro a am b bm same off inside
  have inRange := covered inside
  simp only [tree, List.mem_cons, List.not_mem_nil, _root_.or_false] at am bm
  rcases am with rfl | rfl <;> rcases bm with rfl | rfl
  · exact ⟨⟨.initialized, .active⟩, by simp [root, inRange],
      by simpa [root, Sparse.Item.effective, inRange] using ReadEntry.same _⟩
  · cases same
  · cases same
  · refine ⟨⟨.initialized, .reserved false⟩, by simp [child, inRange], ?_⟩
    simp only [child, Sparse.Item.effective, inRange, ite_true, Option.getD_some]
    exact ReadEntry.inactiveReserved .initialized true false rfl

private theorem source_read : (state true).blocks.read [0] place = some (state true).blocks :=
  read_blocks rfl rfl stable

private theorem target_read : (state false).blocks.read [0] place = some (state false).blocks :=
  (read_transfer rfl rfl rfl tree_related stable entries source_read).2

private theorem run {c : Bool} (read : (state c).blocks.read [0] place = some (state c).blocks) :
    (state c).copy place = some (value c, state c) :=
  (Sparse.State.copy_positive_iff _ _ _ _ (by decide)).mpr ⟨rfl, (state c).blocks, read, rfl⟩

private theorem step {c : Bool} (read : (state c).blocks.read [0] place = some (state c).blocks) :
    Source.PrimStep Source.CopyBindHead (.copy (.place place)) (state c) (.val (value c)) (state c) [] :=
  (Source.prim_step_copy_iff Source.HeadBounds.copyBind _ _ _ _ _).mpr ⟨_, run read, rfl, rfl⟩

private theorem noPrivate : PublicRange maps (state true) place := by
  intro loc _
  simp [maps, Maps.empty, heapletProjection, HeapletView.privateAt, TagView.viewByte, Iris.Std.get?_empty]

private theorem state_related :
    StateRel PublicScalar.Observation (heapletProjection (state true).blocks.layout maps.tags maps.target)
      (callProjection (state true).blocks.layout maps.calls) (state false) (state true) := by
  refine ⟨?_, block_rel, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro loc
    by_cases first : loc = (1, 0) <;> simp [state, first]
  · intro loc _
    left
    intro byte lookup
    by_cases first : loc = (1, 0)
    · subst loc
      exact ⟨.poison, rfl, Or.inr rfl⟩
    · exact ⟨byte, by simpa [state, first] using lookup, Or.inl rfl⟩
  · simp [maps, Maps.empty, callProjection, Iris.Std.get?_empty]
  · intro c d p q tag loc _ first
    simp [maps, Maps.empty, callProjection, Iris.Std.get?_empty] at first

private theorem empty_calls (c : Bool) : CallResource.Interprets ∅ (state c) := by
  constructor <;> intros <;> simp_all [Iris.Std.get?_empty]

private theorem empty_views : TagView.Mixed.Interpretation maps.tags ∅ ∅ (state false) (state true) := by
  have projects (c : Bool) : TagView.Mixed.Projects maps.tags ∅ (state c) := by
    constructor <;> intros <;> simp_all [TagView.viewByte, Iris.Std.get?_empty]
  refine ⟨?_, projects false, projects true, fun _ _ => rfl⟩
  intro tag kind found
  by_cases same : tag = 1
  · subst tag
    decide
  · change get? (Iris.Std.insert (∅ : TagView.Table) 1 .publicTag) tag = some kind at found
    rw [Iris.Std.get?_insert_ne (Ne.symm same), Iris.Std.get?_empty] at found
    contradiction

variable {GF : BundledGFunctors} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
  [CallResource.Simulation.Program.Resource GF] [CallResource.Public.Resource GF] [Taint.Resource GF]
local bi (IProp GF)

omit [CallResource.Resource GF] [HeapView.Resource GF]
  [CallResource.Simulation.Program.Resource GF] [Taint.Resource GF] in
private theorem public_heap {names : Composite.Names} {t s : Sparse.State}
    {view : HeapletView} {owners : CallMap}
    (target : t.heap = (state false).heap) (source : s.heap = (state true).heap) :
    ⊢ PublicHeap.Related (GF := GF) names.borrow.tags names.publicCalls view owners t s := by
  iunfold PublicHeap.Related
  isplit
  · exact pure_intro (fun loc => by rw [target, source]; exact state_related.heapDomain loc)
  imodintro
  iintro %loc %present
  ileft
  iunfold PublicScalar.At
  imodintro
  iintro %byte %lookup
  rw [target] at lookup
  by_cases first : loc = (1, 0)
  · subst loc
    iexists .poison
    simp only [PublicScalar.Related, PublicScalar.withCalls]
    isplit
    · exact pure_intro (by rw [source]; rfl)
    · itrivial
  · have lookupS : s.heap loc = some byte := by rw [source]; simpa [state, first] using lookup
    have integer : ∃ n, byte = .integer n := by
      by_cases second : loc = (1, 1)
      · subst loc
        cases lookup
        exact ⟨12, rfl⟩
      · by_cases foreign : loc = (2, 0)
        · subst loc
          cases lookup
          exact ⟨37, rfl⟩
        · simp [state, first, second, foreign] at lookup
    obtain ⟨n, rfl⟩ := integer
    iexists .integer n
    simp only [PublicScalar.Related, PublicScalar.withCalls]
    iframe %lookupS

theorem copy_two_bytes :
    ⊢ |==> ∃ names : Composite.Names,
      WithPublicHeap (GF := GF) names ∅ ∅ PublicScalar.Observation maps (state false) (state true) ∗
      Results names.borrow.tags names.publicCalls (value false) (value true) ∗
      PublicScalar.At names.borrow.tags names.publicCalls (state false) (state true) (2, 0) ∗
      ⌜(state true).blocks 1 ≠ (state false).blocks 1 ∧
        Source.PrimStep Source.CopyBindHead (.copy (.place place)) (state false) (.val (value false))
          (state false) [] ∧
        Source.PrimStep Source.CopyBindHead (.copy (.place place)) (state true) (.val (value true))
          (state true) []⌝ := by
  have init := CallResource.Simulation.init_empty (GF := GF) PublicScalar.Observation
  simp only [World, CallResource.World, TagView.Mixed.Views] at init
  imod init with ⟨%borrow, _, ⟨_, callAuth⟩, ⟨_, tagAuth, targetAuth, sourceAuth⟩⟩
  imod (CallResource.Simulation.Program.init (GF := GF) ∅ ∅) with ⟨%programs, #tables⟩
  imod (CallResource.Public.init (GF := GF) borrow.calls (state false) (state true)) with ⟨%calls, registry⟩
  imod (Taint.init (GF := GF) (state true)) with ⟨%taint, taintAuth⟩
  imod (TagView.insert (tag := 1) (next := .publicTag) (by simp [Iris.Std.get?_empty]) iprop(True))
    $$ [$tagAuth] with ⟨tagAuth, #tag, _⟩
  let names : Composite.Names := ⟨programs, borrow, calls, taint⟩
  ihave #heap := public_heap (GF := GF) (names := names) (t := state false) (s := state true)
    (view := heapletProjection (state true).blocks.layout maps.tags maps.target)
    (owners := callProjection (state true).blocks.layout maps.calls) rfl rfl
  ihave #other := (PublicHeap.at_public (GF := GF) (t := state false) (s := state true)
    (tags := names.borrow.tags) (publicCalls := names.publicCalls)
    (view := heapletProjection (state true).blocks.layout maps.tags maps.target)
    (owners := callProjection (state true).blocks.layout maps.calls) (loc := (2, 0)) (by rfl) (by
    simp [maps, Maps.empty, heapletProjection, HeapletView.privateAt, TagView.viewByte, Iris.Std.get?_empty])) $$ heap
  have related := state_related
  have views := empty_views
  simp only [maps, Maps.empty] at related views
  isimp only [names, maps, Maps.empty] at heap
  ihave world : WithPublicHeap (GF := GF) names ∅ ∅ PublicScalar.Observation maps (state false) (state true)
      $$ [callAuth tagAuth targetAuth sourceAuth registry taintAuth]
  · simp only [names, WithPublicHeap, Interp, World, CallResource.World, TagView.Mixed.Views, maps, Maps.empty]
    iframe tables %related callAuth tagAuth targetAuth sourceAuth registry taintAuth heap %views
    exact pure_intro ⟨empty_calls false, empty_calls true⟩
  ihave #pointer : PublicScalar.Related names.borrow.tags names.publicCalls
      (.pointer place.location place.tag) (.pointer place.location place.tag) $$ []
  · isimp only [names, place, PublicScalar.Related, PublicScalar.withCalls]
    iframe tag
    exact pure_intro ⟨trivial, trivial⟩
  have matchStep := match_directional (GF := GF) names (maps := maps)
    (targetProgram := ∅) (sourceProgram := ∅) (scalar := PublicScalar.Observation)
    Source.HeadBounds.copyBind Source.HeadBounds.copyBind rfl (by decide) rfl rfl stable
    entries noPrivate ⟨_, _, _, step source_read⟩ (step target_read)
    iprop(PublicScalar.At names.borrow.tags names.publicCalls (state false) (state true) (2, 0))
  ihave ⟨%vt, %vs, %back, %matched, world, results, #framed⟩ := matchStep $$ [$world $pointer $other]
  rcases matched with ⟨out, _, _, rfl, source⟩
  cases out
  obtain ⟨actual, copy, result, _⟩ := (Source.prim_step_copy_iff Source.HeadBounds.copyBind _ _ _ _ _).mp source
  have same : actual = value true := congrArg Prod.fst (Option.some.inj (copy.symm.trans (run source_read)))
  subst actual
  cases result
  imodintro
  iexists names
  iframe world results framed
  exact pure_intro ⟨trees_differ, step target_read, source⟩

private theorem freeze_view_key {key : Sparse.NumericTag × Block} {bytes : HeapView.Contents}
    (found : get? freezePublicView key = some bytes) : key = (1, 1) ∧ bytes = freezeBytes := by
  by_cases same : key = (1, 1)
  · subst key
    exact ⟨rfl, Option.some.inj found |>.symm⟩
  · rw [freezePublicView, Iris.Std.get?_insert_ne (Ne.symm same), Iris.Std.get?_empty] at found
    contradiction

private theorem freeze_view_byte {tag : Sparse.NumericTag} {loc : Location} {value : Sparse.Scalar}
    (found : TagView.viewByte freezePublicView tag loc = some value) :
    tag = 1 ∧ ((loc = (1, 1) ∧ value = .integer 12) ∨ (loc = (1, 2) ∧ value = .integer 25)) := by
  unfold TagView.viewByte at found
  cases atKey : get? freezePublicView (tag, loc.1) with
  | none => simp [atKey] at found
  | some bytes =>
    obtain ⟨key, rfl⟩ := freeze_view_key atKey
    have tagEq : tag = 1 := congrArg Prod.fst key
    have blockEq := congrArg Prod.snd key
    cases loc with
    | mk block off =>
      change block = 1 at blockEq
      subst block tag
      have atOff : get? freezeBytes off = some value := by simpa [atKey] using found
      refine ⟨rfl, ?_⟩
      by_cases one : off = 1
      · subst off
        exact Or.inl ⟨rfl, (Option.some.inj atOff).symm⟩
      · rw [freezeBytes, Iris.Std.get?_insert_ne (Ne.symm one)] at atOff
        by_cases two : off = 2
        · subst off
          exact Or.inr ⟨rfl, (Option.some.inj atOff).symm⟩
        · rw [TagView.Mixed.byteAt, Iris.Std.get?_insert_ne (Ne.symm two),
            Iris.Std.get?_empty] at atOff
          contradiction

private theorem mixed_view_key {side : Bool} {key : Sparse.NumericTag × Block}
    {bytes : HeapView.Contents} (found : get? (freezeView side) key = some bytes) :
    (key = (1, 1) ∧ bytes = freezeBytes) ∨ (key = (3, 3) ∧ bytes = privateBytes side) := by
  by_cases same : key = (3, 3)
  · subst key
    exact Or.inr ⟨rfl, (Option.some.inj found).symm⟩
  · rw [freezeView, Iris.Std.get?_insert_ne (Ne.symm same)] at found
    exact Or.inl (freeze_view_key found)

private theorem mixed_view_byte {side : Bool} {tag : Sparse.NumericTag} {loc : Location}
    {value : Sparse.Scalar} (found : TagView.viewByte (freezeView side) tag loc = some value) :
    (tag = 1 ∧ ((loc = (1, 1) ∧ value = .integer 12) ∨ (loc = (1, 2) ∧ value = .integer 25))) ∨
      (tag = 3 ∧ loc = (3, 0) ∧ value = privateValue side) := by
  by_cases same : (tag, loc.1) = (3, 3)
  · obtain ⟨tagEq, blockEq⟩ := Prod.mk.inj same
    subst tag
    unfold TagView.viewByte at found
    rw [blockEq] at found
    have atOff : get? (privateBytes side) loc.2 = some value := found
    by_cases zero : loc.2 = 0
    · rw [zero] at atOff
      exact Or.inr ⟨rfl, Prod.ext blockEq zero, (Option.some.inj atOff).symm⟩
    · rw [privateBytes, TagView.Mixed.byteAt, Iris.Std.get?_insert_ne (Ne.symm zero),
        Iris.Std.get?_empty] at atOff
      contradiction
  · have old : TagView.viewByte freezePublicView tag loc = some value := by
      simpa only [TagView.viewByte, freezeView, Iris.Std.get?_insert_ne (Ne.symm same)] using found
    exact Or.inl (freeze_view_byte old)

private theorem freeze_private :
    (heapletProjection (freezeState true .frozen).blocks.layout freezeMaps.tags freezeMaps.target).privateAt
      (callProjection (freezeState true .frozen).blocks.layout freezeMaps.calls) (3, 0) :=
  Or.inl ⟨3, rfl, rfl⟩

private theorem freeze_no_private (loc : Location) (away : loc ≠ (3, 0)) :
    ¬ (heapletProjection (freezeState true .frozen).blocks.layout freezeMaps.tags freezeMaps.target).privateAt
      (callProjection (freezeState true .frozen).blocks.layout freezeMaps.calls) loc := by
  intro held
  rcases held with ⟨tag, kind, present⟩ | ⟨c, tag, payload, _, owner, _⟩
  · obtain ⟨value, byteAt⟩ := Option.isSome_iff_exists.mp present
    rcases mixed_view_byte byteAt with ⟨rfl, _⟩ | ⟨_, same, _⟩
    · cases (show some TagView.Kind.publicTag = some .localTag from kind)
    · exact away same
  · simp [freezeMaps, Maps.empty, callProjection, Iris.Std.get?_empty] at owner

private theorem freeze_covered {off : Int} (inside : off ∈ freezePlace.offsets) : off = 0 ∨ off = 1 := by
  simpa [freezePlace, Sparse.Place.offsets, List.range_succ] using inside

private theorem freeze_related :
    ProtectedWrite.SparseTreeEqual [0] .forwards (freezeTree .frozen) (freezeTree .active) := by
  intro off
  refine ⟨rfl, ?_⟩
  intro a am b bm tag
  simp only [freezeTree, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, _root_.or_false] at am bm
  rcases am with rfl | rfl <;> rcases bm with rfl | rfl
  · exact ⟨rfl, .refl _⟩
  · cases tag
  · cases tag
  · refine ⟨rfl, ?_⟩
    by_cases zero : off = 0
    · simp only [Sparse.Item.project, Sparse.Item.effective, freezeChild, zero, ite_true, Option.getD_some]
      exact .directional .initialized (.active rfl)
    · by_cases extra : off = 1 ∨ off = 2 <;>
        simp [Sparse.Item.project, Sparse.Item.effective, freezeChild, zero, extra] <;>
        exact .refl _

private theorem freeze_state_related :
    StateRel PublicScalar.Observation
      (heapletProjection (freezeState true .frozen).blocks.layout freezeMaps.tags freezeMaps.target)
      (callProjection (freezeState true .frozen).blocks.layout freezeMaps.calls)
      (freezeState false .active) (freezeState true .frozen) := by
  refine ⟨?_, ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro loc
    by_cases privateLoc : loc = (3, 0)
    · simp [freezeState, privateLoc]
    · by_cases extra : loc = (1, 2)
      · simp [freezeState, extra]
      · simpa [freezeState, privateLoc, extra] using state_related.heapDomain loc
  · intro block
    by_cases first : block = 1
    · subst block
      exact freeze_related
    · by_cases privateBlock : block = 3
      · subst block
        intro off
        refine ⟨rfl, ?_⟩
        intro a am b bm _
        have ea : a = (Entry.Allocation.root 3).project off := by simpa using am
        have eb : b = (Entry.Allocation.root 3).project off := by simpa using bm
        subst a b
        exact ⟨rfl, .refl _⟩
      · change ProtectorEnd.BlockEqual [0] _ _
        simpa only [freezeState, replaceBlock, privateBlock, first, ite_false] using block_rel block
  · intro loc present
    by_cases privateLoc : loc = (3, 0)
    · subst loc
      exact Or.inr freeze_private
    · left
      by_cases extra : loc = (1, 2)
      · subst loc
        intro byte lookup
        cases lookup
        exact ⟨.integer 25, rfl, Or.inl rfl⟩
      · have presentOld : ((state false).heap loc).isSome = true := by
          simpa [freezeState, privateLoc, extra] using present
        rcases state_related.heap loc presentOld with publicByte | privateAt
        · simpa only [PublicAt, freezeState, privateLoc, extra, ite_false] using publicByte
        · simp [maps, Maps.empty, heapletProjection, HeapletView.privateAt,
            TagView.viewByte, Iris.Std.get?_empty] at privateAt
  · simp [freezeMaps, Maps.empty, callProjection, Iris.Std.get?_empty]
  · intro c d p q tag loc _ first
    simp [freezeMaps, Maps.empty, callProjection, Iris.Std.get?_empty] at first

private theorem freeze_stable : Materialized freezePlace [0] (freezeTree .frozen) := by
  intro item member off inside
  have inRange := freeze_covered inside
  have notExtra : off ≠ 2 := by omega
  simp only [freezeTree, List.mem_cons, List.not_mem_nil, _root_.or_false] at member
  rcases member with rfl | rfl
  · exact ⟨⟨.initialized, .active⟩, by simp [freezeRoot, root, inRange, notExtra],
      by simp [freezeRoot, root, Sparse.Item.readAt, Sparse.Item.effective, inRange, notExtra]; rfl⟩
  · rcases inRange with rfl | rfl <;> exact ⟨⟨.initialized, .frozen⟩, rfl, rfl⟩

private theorem freeze_entries : UpdatingEntries freezePlace [0] (freezeTree .frozen) (freezeTree .active) := by
  intro a am b bm same off inside
  have inRange := freeze_covered inside
  have notExtra : off ≠ 2 := by omega
  simp only [freezeTree, List.mem_cons, List.not_mem_nil, _root_.or_false] at am bm
  rcases am with rfl | rfl <;> rcases bm with rfl | rfl
  · exact ⟨⟨.initialized, .active⟩, by simp [freezeRoot, root, inRange, notExtra],
      by simpa [freezeRoot, root, Sparse.Item.effective, inRange, notExtra] using UpdatingEntry.stable (ReadEntry.same _)⟩
  · cases same
  · cases same
  · rcases inRange with rfl | rfl
    · exact ⟨⟨.initialized, .active⟩, rfl, .freeze rfl rfl⟩
    · exact ⟨⟨.initialized, .frozen⟩, rfl, .stable (.same _)⟩

private theorem frozen_source_read :
    (freezeState true .frozen).blocks.read [0] freezePlace = some (freezeState true .frozen).blocks :=
  read_blocks rfl rfl freeze_stable

private theorem frozen_target_read :
    (freezeState false .active).blocks.read [0] freezePlace = some (freezeState false .frozen).blocks := by
  have rootRead : freezeRoot.read [0] [0] [0, 1] = some freezeRoot := by
    simp only [Sparse.Item.read]
    split
    · congr 2
      funext off
      by_cases inside : off ∈ ([0, 1] : List Int)
      · have inRange : off = 0 ∨ off = 1 := by simpa using inside
        have notExtra : off ≠ 2 := by omega
        simp [inside, freezeRoot, root, Sparse.Item.readAt, Sparse.Item.effective, inRange, notExtra]; rfl
      · simp [inside, freezeRoot, root]
    · contradiction
  have childRead : (freezeChild .active).read [0] [0] [0, 1] = some (freezeChild .frozen) := by
    simp only [Sparse.Item.read]
    split
    · congr 2
      funext off
      by_cases inside : off ∈ ([0, 1] : List Int)
      · have inRange : off = 0 ∨ off = 1 := by simpa using inside
        rcases inRange with rfl | rfl <;> rfl
      · have outside : off ≠ 0 := by
          intro zero
          subst off
          exact inside (by simp)
        simp [inside, freezeChild, outside]
    · contradiction
  have found : (freezeState false .active).blocks 1 = some (freezeTree .active) := rfl
  have mapped : (freezeTree .active).mapM (fun item => item.read [0] [0] [0, 1]) =
      some (freezeTree .frozen) := by
    simp [freezeTree, List.mapM_cons, rootRead, childRead]
  unfold Sparse.Blocks.read
  change ((freezeState false .active).blocks 1 >>= _) = _
  rw [found]
  have hasTag : ((freezeTree .active).map Sparse.Item.info).any (fun info => info.tag == freezePlace.tag) = true := rfl
  simp only [bind, Option.bind_some, hasTag, ite_true]
  change (((freezeTree .active).mapM (fun item => item.read [0] [0] [0, 1])) >>= _) = _
  rw [mapped]
  simp only [bind, Option.bind_some, Option.pure_def, Option.some.injEq]
  funext b
  by_cases selected : b = 1 <;> simp [freezeState, freezePlace, replaceBlock, selected]

private theorem freezing_step {side : Bool} {before after : Permission}
    (read : (freezeState side before).blocks.read [0] freezePlace = some (freezeState side after).blocks) :
    Source.PrimStep Source.CopyBindHead (.copy (.place freezePlace)) (freezeState side before)
      (.val (value side)) (freezeState side after) [] := by
  apply (Source.prim_step_copy_iff Source.HeadBounds.copyBind _ _ _ _ _).mpr
  refine ⟨_, (Sparse.State.copy_positive_iff _ _ _ _ (by decide)).mpr ?_, rfl, rfl⟩
  exact ⟨rfl, _, read, rfl⟩

private theorem frozen_changed :
    (freezeState false .frozen).blocks 1 ≠ (freezeState false .active).blocks 1 := by
  intro eq
  have entries := congrArg (fun blocks : Option Sparse.Tree =>
    blocks.bind (fun items => items[1]?.bind (fun i => i.entries 0))) eq
  cases (show some (⟨.initialized, .frozen⟩ : LazyPermission) = some ⟨.initialized, .active⟩ from entries)

private theorem freeze_block {c : Bool} {perm : Permission} {b : Block} {tree : Sparse.Tree}
    (found : (freezeState c perm).blocks b = some tree) :
    (b = 1 ∧ tree = freezeTree perm) ∨
    (b = 2 ∧ tree = [Entry.Allocation.root 2]) ∨
    (b = 3 ∧ tree = [Entry.Allocation.root 3]) := by
  by_cases h1 : b = 1
  · exact Or.inl ⟨h1, by simpa [freezeState, replaceBlock, h1] using found.symm⟩
  by_cases h2 : b = 2
  · exact Or.inr (Or.inl ⟨h2, by simpa [freezeState, replaceBlock, state, h2] using found.symm⟩)
  by_cases h3 : b = 3
  · exact Or.inr (Or.inr ⟨h3, by simpa [freezeState, replaceBlock, h3] using found.symm⟩)
  simp [freezeState, replaceBlock, state, h1, h2, h3] at found

private theorem freeze_heap_domain (c : Bool) (perm : Permission) (loc : Location) :
    (freezeState c perm).heap loc ≠ none ↔
      loc ∈ ([(1, 0), (1, 1), (1, 2), (2, 0), (3, 0)] : List Location) := by
  simp only [freezeState, state, List.mem_cons, List.not_mem_nil, _root_.or_false]
  split <;> try simp_all
  split <;> try simp_all
  split <;> try simp_all
  split <;> try simp_all

private theorem entry_none {item : Sparse.Item} {off : Int} (noneAt : item.entries off = none)
    (lazyDisabled : item.info.defaultPerm = .disabled) :
    item.effective off = ⟨.lazy, .disabled⟩ := by
  simp [Sparse.Item.effective, noneAt, lazyDisabled]

private theorem singleton_root_valid (tag : Sparse.NumericTag) : (Entry.Allocation.root tag).Valid := by
  refine ⟨⟨[0], ?_⟩, fun h => Permission.noConfusion h, ?_, ?_, ?_⟩
  · intro off hit
    by_cases h : off = 0
    · simp [h]
    · simp [Entry.Allocation.root, h] at hit
  · intro _ prot
    simp [Entry.Allocation.root] at prot
  · intro off value hit
    by_cases h : off = 0 <;> simp [Entry.Allocation.root, h] at hit
    subst value
    exact fun _ => rfl
  · intro _ _ _ disabled
    exact (disabled rfl).elim

private theorem freeze_items {c : Bool} {perm : Permission} {b : Block} {tree : Sparse.Tree}
    (found : (freezeState c perm).blocks b = some tree) (item : Sparse.Item) (mem : item ∈ tree) :
    item.Valid := by
  rcases freeze_block found with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · simp only [freezeTree, List.mem_cons, List.not_mem_nil, _root_.or_false] at mem
    rcases mem with rfl | rfl
    · refine ⟨⟨[0, 1, 2], ?_⟩, fun h => Permission.noConfusion h, ?_, ?_, ?_⟩
      · intro off hit
        by_cases h2 : off = 2 <;> by_cases h01 : off = 0 ∨ off = 1 <;>
          simp_all [freezeRoot, root, List.mem_cons]
      · intro _ prot
        simp [freezeRoot, root, Entry.Allocation.root] at prot
      · intro off value hit
        by_cases h2 : off = 2 <;> by_cases h01 : off = 0 ∨ off = 1 <;>
          simp [freezeRoot, root, h2, h01] at hit <;> subst value <;> exact fun _ => rfl
      · intro _ _ _ disabled
        exact (disabled rfl).elim
    · refine ⟨⟨[0, 1, 2], ?_⟩, fun h => Permission.noConfusion h, ?_, ?_, ?_⟩
      · intro off hit
        by_cases h0 : off = 0 <;> by_cases h12 : off = 1 ∨ off = 2 <;>
          simp_all [freezeChild, List.mem_cons]
      · intro _ prot
        simp [freezeChild, child] at prot
      · intro off value hit
        by_cases h0 : off = 0 <;> by_cases h12 : off = 1 ∨ off = 2 <;>
          simp [freezeChild, h0, h12] at hit <;> subst value <;> exact fun _ => rfl
      · intro _ _ _ disabled
        exact (disabled rfl).elim
  · cases List.mem_singleton.mp mem
    exact singleton_root_valid 2
  · cases List.mem_singleton.mp mem
    exact singleton_root_valid 3

private theorem singleton_meta (tag : Sparse.NumericTag) (positive : 0 < tag) (fresh : tag < 4) :
    let info := (Entry.Allocation.root tag).info
    0 < tag ∧ ([info].map Sparse.ItemInfo.tag).Nodup ∧
      (∃ root ∈ [info], root.ancestors = [] ∧ root.protector = none ∧ root.defaultPerm = .disabled ∧
        ∀ i ∈ [info], i = root ∨ root.tag ∈ i.ancestors) ∧
      ∀ i ∈ [info], i.tag < 4 ∧
        (∀ prot, i.protector = some prot → prot.call < 1) ∧
        ∀ parents parent rest, i.ancestors = parents ++ parent :: rest →
          ∃ ancestor ∈ [info], ancestor.tag = parent ∧ ancestor.ancestors = parents := by
  exact ⟨positive, by simp, ⟨_, List.mem_cons_self, rfl, rfl, rfl, by simp⟩, by
    simpa [Entry.Allocation.root] using fresh⟩

private theorem freeze_metadata (c : Bool) (perm : Permission) :
    let s := freezeState c perm
    Sparse.MetadataValid s.blocks.layout s.heap s.calls s.nextTag s.nextCall := by
  dsimp only
  have locate {b : Block} {infos : List Sparse.ItemInfo}
      (found : (freezeState c perm).blocks.layout b = some infos) :
      (b = 1 ∧ infos = (freezeTree perm).map Sparse.Item.info) ∨
      (b = 2 ∧ infos = [(Entry.Allocation.root 2).info]) ∨
      (b = 3 ∧ infos = [(Entry.Allocation.root 3).info]) := by
    unfold Sparse.Blocks.layout at found
    cases h : (freezeState c perm).blocks b with
    | none => simp [h] at found
    | some tree =>
      simp only [h, Option.map_some, Option.some.injEq] at found
      rcases freeze_block h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, found.symm⟩
      · exact Or.inr (Or.inl ⟨rfl, found.symm⟩)
      · exact Or.inr (Or.inr ⟨rfl, found.symm⟩)
  refine ⟨⟨[1, 2, 3], ?_⟩, ⟨_, fun loc hit => (freeze_heap_domain c perm loc).mp hit⟩,
    (by change ([0] : List Nat).Nodup; simp), (by change ∀ call ∈ ([0] : List Nat), call < 1; decide), ?_, ?_, ?_⟩
  · intro b hit
    cases h : (freezeState c perm).blocks.layout b with
    | none => exact (hit h).elim
    | some infos => rcases locate h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  · intro b infos h
    rcases locate h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, by change ([0, 1] : List Nat).Nodup; decide, ?_, ?_⟩
      · refine ⟨freezeRoot.info, by simp [freezeTree], rfl, rfl, rfl, ?_⟩
        intro item mem
        simp only [freezeTree, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, _root_.or_false] at mem
        rcases mem with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr List.mem_cons_self
      · intro item mem
        simp only [freezeTree, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, _root_.or_false] at mem
        rcases mem with rfl | rfl
        · refine ⟨by change 0 < (4 : Nat); decide, ?_, ?_⟩
          · intro prot impossible
            cases (show none = some prot from impossible)
          · intro parents tag rest impossible
            change [] = parents ++ tag :: rest at impossible
            simp at impossible
        · refine ⟨by change 1 < (4 : Nat); decide, ?_, ?_⟩
          · intro prot impossible
            cases (show none = some prot from impossible)
          · intro parents tag rest anc
            change [0] = parents ++ tag :: rest at anc
            cases parents with
            | nil =>
              simp at anc
              rcases anc with ⟨rfl, rfl⟩
              exact ⟨freezeRoot.info, by simp [freezeTree], rfl, rfl⟩
            | cons parent parents =>
              simp at anc
    · exact singleton_meta 2 (by decide) (by decide)
    · exact singleton_meta 3 (by decide) (by decide)
  · intro b d xs ys i j hb hd hi hj tag
    rcases locate hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases locate hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | rfl | simp only [freezeTree, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        _root_.or_false] at hi hj
    all_goals
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        exact False.elim (by
          simp [freezeRoot, root, freezeChild, child, Entry.Allocation.root] at tag)
  · intro b
    constructor
    · intro someBlock
      obtain ⟨infos, h⟩ := Option.isSome_iff_exists.mp someBlock
      rcases locate h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨0, by simp [freeze_heap_domain]⟩
    · rintro ⟨off, hit⟩
      have covered := (freeze_heap_domain c perm (b, off)).mp hit
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at covered
      rcases covered with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl

private theorem freeze_root_initialized {off : Int} (covered : off = 0 ∨ off = 1 ∨ off = 2) :
    freezeRoot.effective off = ⟨.initialized, .active⟩ := by
  rcases covered with rfl | rfl | rfl <;> rfl

private theorem freeze_child_covered {perm : Permission} {off : Int}
    (initialized : ((freezeChild perm).effective off).init = .initialized) :
    off = 0 ∨ off = 1 ∨ off = 2 := by
  by_cases h0 : off = 0
  · exact Or.inl h0
  by_cases h12 : off = 1 ∨ off = 2
  · exact Or.inr h12
  have absent : (freezeChild perm).entries off = none := by simp [freezeChild, h0, h12]
  rw [entry_none absent rfl] at initialized
  cases initialized

private theorem freeze_child_parent {perm : Permission} :
    ¬ Source.childOrSelf (freezeChild perm) freezeRoot := by
  rintro (eq | desc)
  · cases (show 1 = 0 from congrArg (fun (item : Sparse.Item) => item.info.tag) eq)
  · exact (List.not_mem_nil desc)

private theorem freeze_wf (c : Bool) (perm : Permission) : Source.StateWF (freezeState c perm) := by
  refine ⟨⟨freeze_metadata c perm, fun _ _ found item mem => freeze_items found item mem⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro b tree found rootItem mem ancestors off
    rcases freeze_block found with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [freezeTree, List.mem_cons, List.not_mem_nil, _root_.or_false] at mem
      rcases mem with rfl | rfl
      · by_cases h2 : off = 2 <;> by_cases h0 : off = 0 <;> by_cases h1 : off = 1 <;>
          simp [freezeRoot, root, h2, h0, h1, freezeState, state]
      · cases (show [0] = ([] : List Nat) from ancestors)
    · cases List.mem_singleton.mp mem
      by_cases h : off = 0 <;> simp [Entry.Allocation.root, h, freezeState, state]
    · cases List.mem_singleton.mp mem
      by_cases h : off = 0 <;> simp [Entry.Allocation.root, h, freezeState, state]
  · intro b tree found parent hp child hc rel off initialized
    rcases freeze_block found with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp only [freezeTree, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp hc
      rcases hp with rfl | rfl <;> rcases hc with rfl | rfl
      · exact initialized
      · rw [freeze_root_initialized (freeze_child_covered initialized)]
      · exact (freeze_child_parent rel).elim
      · exact initialized
    · rw [List.mem_singleton.mp hp, ← List.mem_singleton.mp hc]
      exact initialized
    · rw [List.mem_singleton.mp hp, ← List.mem_singleton.mp hc]
      exact initialized
  · intro b tree found parent hp child hc rel off active
    rcases freeze_block found with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp only [freezeTree, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp hc
      rcases hp with rfl | rfl <;> rcases hc with rfl | rfl
      · exact active
      · have initialized := Source.effective_wf
          (freeze_items found _ (by simp [freezeTree])) off active
        rw [freeze_root_initialized (freeze_child_covered initialized)]
      · exact (freeze_child_parent rel).elim
      · exact active
    · rw [List.mem_singleton.mp hp, ← List.mem_singleton.mp hc]
      exact active
    · rw [List.mem_singleton.mp hp, ← List.mem_singleton.mp hc]
      exact active
  · intro b tree found parent hp child hc rel off initialized live
    rcases freeze_block found with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp only [freezeTree, List.mem_cons, List.not_mem_nil, _root_.or_false] at hc
      rcases hc with rfl | rfl <;> cases (show false = true from live)
    · cases List.mem_singleton.mp hc
      cases (show false = true from live)
    · cases List.mem_singleton.mp hc
      cases (show false = true from live)
  · intro b tree found first hf second hs rel off active
    rcases freeze_block found with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp only [freezeTree, List.mem_cons, List.not_mem_nil, _root_.or_false] at hf hs
      rcases hf with rfl | rfl <;> rcases hs with rfl | rfl <;>
        simp [accessRelation, Sparse.ItemInfo.path, freezeRoot, root, freezeChild, child, Entry.Allocation.root] at rel
    · cases List.mem_singleton.mp hf
      cases List.mem_singleton.mp hs
      simp [accessRelation] at rel
    · cases List.mem_singleton.mp hf
      cases List.mem_singleton.mp hs
      simp [accessRelation] at rel

private theorem freeze_calls :
    CallResource.Interprets ∅ (freezeState false .active) ∧
      CallResource.Interprets ∅ (freezeState true .frozen) := by
  constructor <;> constructor <;> intros <;> simp_all [Iris.Std.get?_empty]

private theorem freeze_control (c : Bool) (perm : Permission) {loc : Location} {value : Sparse.Scalar}
    (covered : (loc = (1, 1) ∧ value = .integer 12) ∨ (loc = (1, 2) ∧ value = .integer 25)) :
    TagView.PublicControl (freezeState c perm) loc 1 value := by
  have block : loc.1 = 1 := by rcases covered with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  have byte : (freezeState c perm).heap loc = some value := by
    rcases covered with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have childFrozen : (freezeChild perm).effective loc.2 = ⟨.initialized, .frozen⟩ := by
    rcases covered with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  have rootActive : freezeRoot.effective loc.2 = ⟨.initialized, .active⟩ := by
    rcases covered with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  intro tree found item mem tag _
  rw [block] at found
  have eq : freezeTree perm = tree := Option.some.inj found
  subst tree
  simp only [freezeTree, List.mem_cons, List.not_mem_nil, _root_.or_false] at mem
  rcases mem with rfl | rfl
  · cases (show 0 = 1 from tag)
  · refine ⟨⟨childFrozen, ?_⟩, byte⟩
    intro other member
    simp only [freezeTree, List.mem_cons, List.not_mem_nil, _root_.or_false] at member
    rcases member with rfl | rfl
    · change (freezeRoot.effective loc.2).permission ≠ Permission.disabled
      rw [rootActive]
      intro impossible
      cases impossible
    · exact True.intro

private theorem freeze_local_control (c : Bool) (perm : Permission) :
    TagView.Mixed.LocalRootControl (freezeState c perm) (3, 0) 3 (privateValue c) :=
  ⟨rfl, Entry.Allocation.root 3, rfl, rfl, rfl, rfl⟩

private theorem freeze_views :
    TagView.Mixed.Interpretation freezeMaps.tags (freezeView false) (freezeView true)
      (freezeState false .active) (freezeState true .frozen) := by
  have projects (c : Bool) (perm : Permission) :
      TagView.Mixed.Projects freezeMaps.tags (freezeView c) (freezeState c perm) := by
    constructor
    · intro tag block bytes found
      rcases mixed_view_key found with ⟨key, _⟩ | ⟨key, rfl⟩
      · have same : tag = 1 := congrArg Prod.fst key
        subst tag
        exact ⟨.publicTag, rfl, by intro impossible; cases impossible⟩
      · have same : tag = 3 := congrArg Prod.fst key
        subst tag
        refine ⟨.localTag, rfl, fun _ empty => ?_⟩
        have read := congrArg (fun map : HeapView.Contents => get? map 0) empty
        cases (show some (privateValue c) = none from read)
    · intro tag first second xs ys old new
      rcases mixed_view_key old with ⟨l, _⟩ | ⟨l, _⟩ <;>
        rcases mixed_view_key new with ⟨r, _⟩ | ⟨r, _⟩
      · exact congrArg Prod.snd (l.trans r.symm)
      · cases (show (1 : Nat) = 3 from (congrArg Prod.fst l).symm.trans (congrArg Prod.fst r))
      · cases (show (3 : Nat) = 1 from (congrArg Prod.fst l).symm.trans (congrArg Prod.fst r))
      · exact congrArg Prod.snd (l.trans r.symm)
    · intro tag loc value kind tagAt byteAt
      rcases mixed_view_byte byteAt with ⟨rfl, covered⟩ | ⟨rfl, rfl, rfl⟩
      · have kindEq : .publicTag = kind := Option.some.inj tagAt
        subst kind
        exact freeze_control c perm covered
      · have kindEq : .localTag = kind := Option.some.inj tagAt
        subst kind
        exact freeze_local_control c perm
  refine ⟨?_, projects false .active, projects true .frozen, ?_⟩
  · intro tag kind found
    by_cases three : tag = 3
    · subst tag
      decide
    · by_cases one : tag = 1
      · subst tag
        decide
      · by_cases zero : tag = 0
        · subst tag
          decide
        · change get? freezeTags tag = some kind at found
          rw [freezeTags, freezePublicTags, Iris.Std.get?_insert_ne (Ne.symm three),
            Iris.Std.get?_insert_ne (Ne.symm one), Iris.Std.get?_insert_ne (Ne.symm zero),
            Iris.Std.get?_empty] at found
          contradiction
  · intro tag loc
    unfold TagView.viewByte freezeView
    by_cases same : (tag, loc.1) = (3, 3)
    · simp only [same, Iris.Std.get?_insert_eq rfl]
      by_cases zero : loc.2 = 0
      · rw [zero]
        rfl
      · simp only [Option.bind_some, privateBytes, TagView.Mixed.byteAt,
          Iris.Std.get?_insert_ne (Ne.symm zero), Iris.Std.get?_empty]
    · simp only [Iris.Std.get?_insert_ne (Ne.symm same)]

omit [CallResource.Resource GF] [HeapView.Resource GF]
  [CallResource.Simulation.Program.Resource GF] [Taint.Resource GF] in
private theorem freeze_heap {names : Composite.Names} :
    ⊢ PublicHeap.Related (GF := GF) names.borrow.tags names.publicCalls
      (heapletProjection (freezeState true .frozen).blocks.layout freezeMaps.tags freezeMaps.target)
      (callProjection (freezeState true .frozen).blocks.layout freezeMaps.calls)
        (freezeState false .active) (freezeState true .frozen) := by
  let view : HeapletView := heapletProjection (state true).blocks.layout maps.tags maps.target
  let owners : CallMap := callProjection (state true).blocks.layout maps.calls
  ihave #heap := public_heap (GF := GF) (names := names) (t := state false) (s := state true)
    (view := view) (owners := owners) rfl rfl
  have restore := PublicHeap.update (GF := GF) (tags := names.borrow.tags)
    (publicCalls := names.publicCalls) (view := view) (owners := owners)
    (t := state false) (s := state true) (t' := freezeState false .active) (s' := freezeState true .frozen)
    (view' := heapletProjection (freezeState true .frozen).blocks.layout freezeMaps.tags freezeMaps.target)
    (owners' := callProjection (freezeState true .frozen).blocks.layout freezeMaps.calls)
    (fun loc => loc = (1, 2) ∨ loc = (3, 0)) freeze_state_related.heapDomain
    (fun loc away => by
      have extra : loc ≠ (1, 2) := fun eq => away (Or.inl eq)
      have privateLoc : loc ≠ (3, 0) := fun eq => away (Or.inr eq)
      simp [freezeState, extra, privateLoc])
    (fun loc away => by
      have extra : loc ≠ (1, 2) := fun eq => away (Or.inl eq)
      have privateLoc : loc ≠ (3, 0) := fun eq => away (Or.inr eq)
      simp [freezeState, extra, privateLoc])
    (by
      intro loc _ old
      simp [view, maps, Maps.empty, heapletProjection, HeapletView.privateAt,
        TagView.viewByte, Iris.Std.get?_empty] at old)
  iapply restore $$ heap
  imodintro
  iintro %loc %hit
  rcases hit with ⟨rfl | rfl, _⟩
  · ileft
    iapply (PublicScalar.at_of_lookup (target := .integer 25) (source := .integer 25) rfl rfl)
    simp only [PublicScalar.Related, PublicScalar.withCalls]
    exact pure_intro trivial
  · iright
    exact pure_intro freeze_private

theorem copy_freezes_child :
    ⊢ |==> ∃ names : Composite.Names,
      WithPublicHeap (GF := GF) names ∅ ∅ PublicScalar.Observation freezeMaps
        (freezeState false .frozen) (freezeState true .frozen) ∗
      Results names.borrow.tags names.publicCalls (value false) (value true) ∗
      ghost_map_elem names.borrow.target .discard (1, 1) freezeBytes ∗
      TagView.Fragment names.borrow.tags 3 .localTag ∗
      ghost_map_elem names.borrow.target (.own 1) (3, 3) (privateBytes false) ∗
      ghost_map_elem names.borrow.source (.own 1) (3, 3) (privateBytes true) ∗
      PublicScalar.At names.borrow.tags names.publicCalls (freezeState false .frozen)
        (freezeState true .frozen) (2, 0) ∗
      ⌜(freezeState false .frozen).blocks 1 ≠ (freezeState false .active).blocks 1 ∧
        Source.PrimStep Source.CopyBindHead (.copy (.place freezePlace))
          (freezeState false .active) (.val (value false)) (freezeState false .frozen) [] ∧
        Source.PrimStep Source.CopyBindHead (.copy (.place freezePlace))
          (freezeState true .frozen) (.val (value true)) (freezeState true .frozen) [] ∧
        TagView.PublicControl (freezeState false .frozen) (1, 1) 1 (.integer 12) ∧
        TagView.PublicControl (freezeState false .frozen) (1, 2) 1 (.integer 25) ∧
        TagView.Mixed.LocalRootControl (freezeState false .frozen) (3, 0) 3 (privateValue false) ∧
        TagView.Mixed.LocalRootControl (freezeState true .frozen) (3, 0) 3 (privateValue true) ∧
        Source.StateWF (freezeState false .frozen) ∧ Source.StateWF (freezeState true .frozen)⌝ := by
  have init := CallResource.Simulation.init_empty (GF := GF) PublicScalar.Observation
  simp only [World, CallResource.World, TagView.Mixed.Views] at init
  imod init with ⟨%borrow, _, ⟨_, callAuth⟩, ⟨_, tagAuth, targetAuth, sourceAuth⟩⟩
  imod (CallResource.Simulation.Program.init (GF := GF) ∅ ∅) with ⟨%programs, #tables⟩
  imod (CallResource.Public.init (GF := GF) borrow.calls (freezeState false .active)
    (freezeState true .frozen)) with ⟨%calls, registry⟩
  imod (Taint.init (GF := GF) (freezeState true .frozen)) with ⟨%taint, taintAuth⟩
  imod (TagView.insert (tag := 0) (next := .publicTag) (by simp [Iris.Std.get?_empty]) iprop(True))
    $$ [$tagAuth] with ⟨tagAuth, #tag, _⟩
  imod (TagView.insert (tag := 1) (next := .publicTag) (by
    rw [Iris.Std.get?_insert_ne (by decide), Iris.Std.get?_empty]) iprop(True))
    $$ [$tagAuth] with ⟨tagAuth, #childTag, _⟩
  imod ghost_map_insert_persist (m := (∅ : HeapView.Map)) (1, 1) freezeBytes rfl
    $$ targetAuth with ⟨targetAuth, #targetView⟩
  imod ghost_map_insert_persist (m := (∅ : HeapView.Map)) (1, 1) freezeBytes rfl
    $$ sourceAuth with ⟨sourceAuth, #sourceView⟩
  imod (TagView.insert (tag := 3) (next := .localTag) (by
    rw [Iris.Std.get?_insert_ne (by decide), Iris.Std.get?_insert_ne (by decide), Iris.Std.get?_empty])
    iprop(True)) $$ [$tagAuth] with ⟨tagAuth, localTag, _⟩
  imod ghost_map_insert (m := Iris.Std.insert (∅ : HeapView.Map) (1, 1) freezeBytes) (3, 3) (privateBytes false) rfl
    $$ targetAuth with ⟨targetAuth, localTarget⟩
  imod ghost_map_insert (m := Iris.Std.insert (∅ : HeapView.Map) (1, 1) freezeBytes) (3, 3) (privateBytes true) rfl
    $$ sourceAuth with ⟨sourceAuth, localSource⟩
  let names : Composite.Names := ⟨programs, borrow, calls, taint⟩
  let target := freezeState false .active
  let source := freezeState true .frozen
  let view := heapletProjection source.blocks.layout freezeMaps.tags freezeMaps.target
  let owners := callProjection source.blocks.layout freezeMaps.calls
  ihave #heap := freeze_heap (GF := GF) (names := names)
  ihave #other := (PublicHeap.at_public (GF := GF) (t := target) (s := source)
    (tags := names.borrow.tags) (publicCalls := names.publicCalls)
    (view := view) (owners := owners) (loc := (2, 0)) (by rfl) (freeze_no_private (2, 0) (by decide))) $$ heap
  have related := freeze_state_related
  have views := freeze_views
  have heldCalls := freeze_calls
  simp only [freezeMaps, Maps.empty, freezeView, freezePublicView, freezeTags, freezePublicTags] at related views
  isimp only [names, target, source, view, owners, freezeMaps, Maps.empty, freezeView, freezePublicView, freezeTags, freezePublicTags] at heap
  ihave world : WithPublicHeap (GF := GF) names ∅ ∅ PublicScalar.Observation freezeMaps target source
      $$ [callAuth tagAuth targetAuth sourceAuth registry taintAuth]
  · simp only [names, target, source, WithPublicHeap, Interp, World, CallResource.World,
      TagView.Mixed.Views, freezeMaps, Maps.empty, freezeView, freezePublicView, freezeTags, freezePublicTags]
    iframe tables %related %heldCalls callAuth tagAuth targetAuth sourceAuth registry taintAuth heap %views
  ihave #pointer : PublicScalar.Related names.borrow.tags names.publicCalls
      (.pointer freezePlace.location freezePlace.tag) (.pointer freezePlace.location freezePlace.tag) $$ []
  · isimp only [names, freezePlace, PublicScalar.Related, PublicScalar.withCalls]
    iframe tag
    exact pure_intro ⟨trivial, trivial⟩
  have keep : PublicScalar.At (GF := GF) names.borrow.tags names.publicCalls target source (2, 0) ⊢
      PublicScalar.At (GF := GF) names.borrow.tags names.publicCalls
        (freezeState false .frozen) source (2, 0) := by
    simp only [PublicScalar.At, target, freezeState]
    exact .rfl
  ihave #other := keep $$ other
  have matchStep := match_freezing_public_wf (GF := GF) names (maps := freezeMaps)
    (targetProgram := ∅) (sourceProgram := ∅) (scalar := PublicScalar.Observation)
    Source.HeadBounds.copyBind Source.HeadBounds.copyBind rfl (by decide) rfl rfl freeze_stable
    freeze_entries (freeze_wf false .active)
    (freeze_wf true .frozen) ⟨_, _, _, freezing_step frozen_source_read⟩
    (freezing_step frozen_target_read)
    iprop(ghost_map_elem names.borrow.target .discard (1, 1) freezeBytes ∗
      PublicScalar.At names.borrow.tags names.publicCalls (freezeState false .frozen) source (2, 0))
  isimp only [target, source] at world other
  ihave ⟨%vt, %vs, %back, %matched, world, results, #viewFragment, #framed⟩ :=
    matchStep $$ [$world $pointer $targetView $other]
  rcases matched with ⟨out, _, rfl, sourceStep, targetWF, sourceWF⟩
  cases out
  obtain ⟨actual, copy, result, _⟩ := (Source.prim_step_copy_iff Source.HeadBounds.copyBind _ _ _ _ _).mp sourceStep
  have physical : (freezeState true .frozen).copy freezePlace = some (value true, freezeState true .frozen) :=
    (Sparse.State.copy_positive_iff _ _ _ _ (by decide)).mpr ⟨rfl, _, frozen_source_read, rfl⟩
  have same : actual = value true := congrArg Prod.fst (Option.some.inj (copy.symm.trans physical))
  subst actual
  cases result
  isimp only [WithPublicHeap, Interp, World, TagView.Mixed.Views] at world
  icases world with ⟨⟨#programs, ⟨%st, callWorld, ⟨%viewInterp, tagWorld, mt, ms⟩⟩, publicCalls, taint⟩, #heap⟩
  have insideControl : TagView.PublicControl (freezeState false .frozen) (1, 1) 1 (.integer 12) :=
    viewInterp.target.control (kind := .publicTag) rfl rfl
  have outsideControl : TagView.PublicControl (freezeState false .frozen) (1, 2) 1 (.integer 25) :=
    viewInterp.target.control (kind := .publicTag) rfl rfl
  have privateTarget : TagView.Mixed.LocalRootControl (freezeState false .frozen) (3, 0) 3 (privateValue false) :=
    viewInterp.target.control (kind := .localTag) rfl rfl
  have privateSource : TagView.Mixed.LocalRootControl (freezeState true .frozen) (3, 0) 3 (privateValue true) :=
    viewInterp.source.control (kind := .localTag) rfl rfl
  imodintro
  iexists names
  simp only [WithPublicHeap, Interp, World, TagView.Mixed.Views]
  simp only [names]
  iframe programs %st callWorld %viewInterp tagWorld mt ms publicCalls taint heap results viewFragment framed
    localTag localTarget localSource
  exact pure_intro ⟨frozen_changed, freezing_step frozen_target_read, sourceStep,
    insideControl, outsideControl, privateTarget, privateSource, targetWF, sourceWF⟩

section ReservedCopy

open CallResource.Simulation.Guarded.EmptyMain
  (allocated opened protectedState protectedTags views address rootTag writerTag oldTree calls protector payload prologue_wf)

private theorem reserved_is_public :
    ¬ (heapletProjection protectedState.blocks.layout protectedTags views).privateAt
      (callProjection protectedState.blocks.layout calls) address := by
  have kind {tag : Sparse.NumericTag} {actual : TagView.Kind}
      (atTag : get? protectedTags tag = some actual) :
      actual = .publicTag ∨ actual = .reserved := by
    by_cases writer : tag = writerTag
    · subst tag
      exact Or.inr (Option.some.inj atTag.symm)
    by_cases root : tag = rootTag
    · subst tag
      exact Or.inl (Option.some.inj atTag.symm)
    · simp [CallResource.Simulation.Guarded.EmptyMain.protectedTags,
        CallResource.Simulation.Guarded.EmptyMain.publicTags, Iris.Std.get?_insert_ne,
        Ne.symm writer, Ne.symm root, Iris.Std.get?_empty] at atTag
  rintro (⟨tag, atTag, _⟩ | ⟨_, _, _, ⟨tag, _, atTag, _⟩, _, _⟩)
  · rcases kind atTag with impossible | impossible <;> cases impossible
  · rcases kind atTag with impossible | impossible <;> cases impossible

private theorem reserved_read :
    protectedState.blocks.read protectedState.calls reservedCopyPlace = some conflictedBlocks := by
  have offsets : reservedCopyPlace.offsets = [0] := by decide
  have rootAt : (Entry.Allocation.root rootTag).readAt protectedState.calls [rootTag] 0 =
      some ⟨.initialized, .active⟩ := rfl
  have childAt : reservedWriter.readAt protectedState.calls [rootTag] 0 =
      some ⟨.initialized, .reserved true⟩ := by
    change applyAccessPerm .read (.ancestor true) true ⟨.initialized, .reserved false⟩ = _
    simp [applyAccessPerm, applyAccessPermInner, Relation.isLocal, afterAccessInit]
  have root : (Entry.Allocation.root rootTag).read protectedState.calls [rootTag] reservedCopyPlace.offsets =
      some (Entry.Allocation.root rootTag) := by
    simp only [Sparse.Item.read, offsets, List.all_cons, List.all_nil, rootAt, Option.isSome_some,
      Bool.and_true, ite_true, Option.some.injEq]
    congr 1
    funext off
    by_cases h : off = 0
    · simp [h, rootAt]
    · simp [h, Entry.Allocation.root]
  have child : reservedWriter.read protectedState.calls [rootTag] reservedCopyPlace.offsets = some conflictedWriter := by
    simp only [Sparse.Item.read, offsets, List.all_cons, List.all_nil, childAt, Option.isSome_some,
      Bool.and_true, ite_true, Option.some.injEq]
    congr 1
    funext off
    by_cases h : off = 0
    · simp [h, childAt]
    · simp [h]
  have atBlock : protectedState.blocks reservedCopyPlace.location.1 = some [Entry.Allocation.root rootTag, reservedWriter] := rfl
  have present : ([Entry.Allocation.root rootTag, reservedWriter].map Sparse.Item.info).any
      (fun info => info.tag == reservedCopyPlace.tag) = true := rfl
  have path : Sparse.tagPath ([Entry.Allocation.root rootTag, reservedWriter].map Sparse.Item.info) reservedCopyPlace.tag =
      [rootTag] := rfl
  have mapped : [Entry.Allocation.root rootTag, reservedWriter].mapM
      (fun item => item.read protectedState.calls [rootTag] reservedCopyPlace.offsets) =
      some [Entry.Allocation.root rootTag, conflictedWriter] := by
    simp [List.mapM_cons, root, child, bind, Option.pure_def]
  simp only [Sparse.Blocks.read, atBlock, bind, Option.bind_some, present, ite_true, path]
  change ([Entry.Allocation.root rootTag, reservedWriter].mapM
    (fun item => item.read protectedState.calls [rootTag] reservedCopyPlace.offsets) >>= _) = _
  rw [mapped]
  rfl

private theorem reserved_copy :
    protectedState.copy reservedCopyPlace = some ([.poison], conflictedState) :=
  (Sparse.State.copy_positive_iff _ _ _ _ (by decide)).mpr ⟨rfl, conflictedBlocks, reserved_read, rfl⟩

private theorem conflicted_wf : Source.StateWF conflictedState :=
  Source.copy_preserves_wf prologue_wf reserved_copy

theorem copy_conflicts_represented_reserved :
    get? protectedTags rootTag = some .publicTag ∧
    get? protectedTags writerTag = some .reserved ∧
    TagView.viewByte views writerTag address = some .poison ∧
    TagView.Mixed.Interpretation protectedTags views views protectedState protectedState ∧
    (¬ (heapletProjection protectedState.blocks.layout protectedTags views).privateAt
      (callProjection protectedState.blocks.layout calls) address) ∧
    ∃ next,
      Source.PrimStep Source.CopyBindHead (.copy (.place ⟨address, rootTag, 1⟩))
        protectedState (.val [.poison]) next [] ∧
      Source.StateWF protectedState ∧ Source.StateWF next ∧
      CallResource.Interprets calls next ∧
      (∃ tree writer, next.blocks address.1 = some tree ∧
        tree.find? (fun item => item.info.tag == writerTag) = some writer ∧
        writer.effective address.2 = ⟨.initialized, .reserved true⟩) ∧
      ReadReservedControl next address writerTag .poison ∧
      ¬ TagView.Mixed.ReservedControl next address writerTag .poison := by
  have inside : address ∈ reservedCopyPlace.locations := by decide
  have represented := CallResource.Simulation.Guarded.EmptyMain.interpretation
  have before : TagView.Mixed.ReservedControl protectedState address writerTag .poison :=
    represented.target.control (kind := .reserved) rfl rfl
  have conflict := read_distinct_conflicts_reserved reserved_read inside (by decide) prologue_wf before
  have copyStep := (Source.prim_step_copy_iff Source.HeadBounds.copyBind _ _ _ _ _).mpr ⟨_, reserved_copy, rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, represented, reserved_is_public, conflictedState, copyStep, prologue_wf,
    conflicted_wf,
    read_calls (maps := reservedMaps) reserved_read
      CallResource.Simulation.Guarded.EmptyMain.call_interpretation,
    conflict.1, read_reserved_inside reserved_read inside prologue_wf (read_reserved_of_strict before), conflict.2⟩

private theorem conflicted_materialized : Materialized reservedCopyPlace conflictedState.calls conflictedTree := by
  intro item mem off inside
  have atZero : off = 0 := by simpa [reservedCopyPlace, Sparse.Place.offsets, address] using inside
  subst off
  simp only [conflictedTree, List.mem_cons, List.not_mem_nil, _root_.or_false] at mem
  rcases mem with rfl | rfl
  · exact ⟨_, rfl, rfl⟩
  · refine ⟨_, rfl, ?_⟩
    change applyAccessPerm .read (.ancestor true) true ⟨.initialized, .reserved true⟩ = _
    simp [applyAccessPerm, applyAccessPermInner, Relation.isLocal, afterAccessInit]

private theorem conflicted_read :
    conflictedState.blocks.read conflictedState.calls reservedCopyPlace = some conflictedState.blocks :=
  read_blocks rfl rfl conflicted_materialized

private theorem conflicted_copy :
    conflictedState.copy reservedCopyPlace = some ([.poison], conflictedState) :=
  (Sparse.State.copy_positive_iff _ _ _ _ (by decide)).mpr ⟨rfl, _, conflicted_read, rfl⟩

private theorem reserved_trees : ProtectedWrite.SparseTreeEqual conflictedState.calls
    .forwards conflictedTree oldTree := by
  intro off
  refine ⟨rfl, ?_⟩
  intro a ha b hb same
  simp only [conflictedTree, CallResource.Simulation.Guarded.EmptyMain.oldTree, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, _root_.or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact ⟨rfl, .refl _⟩
  · cases (show [0] = [0, 1] from same)
  · cases (show [0, 1] = [0] from same)
  · refine ⟨rfl, ?_⟩
    by_cases here : off = address.2
    · subst off
      exact (reserved_conflict_entry (rel := .ancestor true) rfl rfl).1
    · have equal : conflictedWriter.effective off = reservedWriter.effective off := by
        simp [Sparse.Item.effective, conflictedWriter, here]
      change ProtectedWrite.PermEqUpTo _ _ _ _ _ .forwards (conflictedWriter.effective off)
        (reservedWriter.effective off)
      rw [equal]
      exact .refl _

private theorem reserved_related : StateRel Eq
    (heapletProjection conflictedState.blocks.layout protectedTags views)
    (callProjection conflictedState.blocks.layout calls) protectedState conflictedState := by
  have layout := Sparse.Blocks.read_preserves_layout _ _ _ _ reserved_read
  change conflictedState.blocks.layout = protectedState.blocks.layout at layout
  rw [layout]
  refine { CallResource.Simulation.Guarded.EmptyMain.state_related with blocks := ?_ }
  intro block
  by_cases selected : block = address.1
  · subst block
    exact reserved_trees
  · have unchanged : conflictedState.blocks block = protectedState.blocks block := by
      simp [conflictedState, conflictedBlocks, replaceBlock, selected]
    rw [unchanged]
    exact CallResource.Simulation.Guarded.EmptyMain.state_related.blocks block

private theorem reserved_prologue_views : TagView.Mixed.Interpretation protectedTags views views
    protectedState protectedState ReadReservedControl := by
  have strict := CallResource.Simulation.Guarded.EmptyMain.interpretation
  have mode : TagView.Mixed.Projects protectedTags views protectedState ReadReservedControl := by
    refine ⟨strict.target.kind, strict.target.oneBlock, ?_⟩
    intro tag loc value kind lookup byte
    have control := strict.target.control lookup byte
    cases kind with
    | localTag => exact control
    | active => exact control
    | publicTag => exact control
    | reserved => exact read_reserved_of_strict control
  exact ⟨strict.fresh, mode, mode, strict.domains⟩

private theorem reserved_views : TagView.Mixed.Interpretation protectedTags views views
    protectedState conflictedState ReadReservedControl := by
  have read := read_live_views (maps := reservedMaps) (s := protectedState)
    (tree := oldTree) rfl prologue_wf reserved_read rfl reserved_prologue_views
  exact ⟨fun lookup => (read.fresh lookup).symm, read.source, read.target, fun tag loc => (read.domains tag loc).symm⟩

private theorem reserved_payload : CallResource.Ensures payload writerTag address :=
  ⟨Iris.Std.insert ∅ address (.ensuringAccess .strongly), rfl, rfl⟩

omit [CallResource.Resource GF] [HeapView.Resource GF]
  [CallResource.Simulation.Program.Resource GF] [Taint.Resource GF] in
private theorem reserved_heap (names : Composite.Names) {source : Sparse.State}
    (sameHeap : source.heap = protectedState.heap) :
    ⊢ PublicHeap.Related (GF := GF) names.borrow.tags names.publicCalls
      (heapletProjection source.blocks.layout protectedTags views)
      (callProjection source.blocks.layout calls) protectedState source := by
  simp only [PublicHeap.Related]
  isplit
  · exact pure_intro (fun _ => by rw [sameHeap])
  · imodintro
    iintro %loc %present
    have atAddress : loc = address := by
      by_cases same : loc = address
      · exact same
      · simp [protectedState, Entry.retagRoot, opened, Entry.initCall, allocated,
          Entry.Allocation.withCell, Sparse.empty, same] at present
    subst loc
    ileft
    iapply (PublicScalar.at_of_lookup (target := .poison) (source := .poison) rfl (by rw [sameHeap]; rfl))
    simp only [PublicScalar.Related, PublicScalar.withCalls]
    exact pure_intro trivial

private theorem init_reserved_source (source : Sparse.State)
    (sameHeap : source.heap = protectedState.heap)
    (states : StateRel Eq (heapletProjection source.blocks.layout protectedTags views)
      (callProjection source.blocks.layout calls) protectedState source)
    (callInput : CallResource.Interprets calls source)
    (viewInterp : TagView.Mixed.Interpretation protectedTags views views protectedState source ReadReservedControl)
    :
    ⊢ |==> ∃ names : Composite.Names,
      WithReadPublicHeap (GF := GF) names ∅ ∅ Eq reservedMaps protectedState source ∗
      PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer reservedCopyPlace.location reservedCopyPlace.tag)
        (.pointer reservedCopyPlace.location reservedCopyPlace.tag) ∗
      CallResource.Fragment names.borrow.calls protector payload := by
  have init := CallResource.Simulation.init_empty (GF := GF) Eq
  simp only [World, CallResource.World, TagView.Mixed.Views] at init
  imod init with ⟨%borrow, _, ⟨_, callAuth⟩, ⟨_, tagAuth, targetAuth, sourceAuth⟩⟩
  imod (CallResource.Simulation.Program.init (GF := GF) ∅ ∅) with ⟨%programs, #tables⟩
  imod (CallResource.Public.init (GF := GF) borrow.calls protectedState source) with ⟨%pub, registry⟩
  imod (Taint.init (GF := GF) source) with ⟨%taint, taintAuth⟩
  iunfold CallResource.Authority at callAuth
  imod (ghost_map_insert (m := (∅ : CallResource.Table)) protector (∅ : CallResource.Payload) rfl)
    $$ callAuth with ⟨callAuth, call⟩
  imod (ghost_map_update (γ := borrow.calls)
    (m := Iris.Std.insert (∅ : CallResource.Table) protector ∅)
    (k := protector) (v := ∅) payload) $$ callAuth call with ⟨callAuth, call⟩
  imod (TagView.insert (tag := rootTag) (next := .publicTag) (by simp [Iris.Std.get?_empty]) iprop(True))
    $$ [$tagAuth] with ⟨tagAuth, #tag, _⟩
  have freshTag : get? (Iris.Std.insert (∅ : TagView.Table) rootTag .publicTag) writerTag = none := rfl
  imod (TagView.insert (name := borrow.tags) (next := .reserved) freshTag iprop(True))
    $$ [$tagAuth] with ⟨tagAuth, _, _⟩
  imod (ghost_map_insert (m := (∅ : HeapView.Map)) (writerTag, address.1)
    (TagView.Mixed.byteAt address.2 .poison) rfl) $$ targetAuth with ⟨targetAuth, _⟩
  imod (ghost_map_insert (m := (∅ : HeapView.Map)) (writerTag, address.1)
    (TagView.Mixed.byteAt address.2 .poison) rfl) $$ sourceAuth with ⟨sourceAuth, _⟩
  let names : Composite.Names := ⟨programs, borrow, pub, taint⟩
  ihave #heap := reserved_heap (GF := GF) names sameHeap
  have before := CallResource.Simulation.Guarded.EmptyMain.call_interpretation
  have callsRelated : CallResource.Interprets calls protectedState ∧ CallResource.Interprets calls source :=
    ⟨before, callInput⟩
  simp only [Guarded.EmptyMain.calls, Guarded.EmptyMain.openCalls, Guarded.EmptyMain.protectedTags,
    Guarded.EmptyMain.publicTags, Guarded.EmptyMain.views, TagView.Mixed.writeByte] at states callsRelated viewInterp
  isimp only [names, Guarded.EmptyMain.calls, Guarded.EmptyMain.openCalls,
    Guarded.EmptyMain.protectedTags, Guarded.EmptyMain.publicTags, Guarded.EmptyMain.views, TagView.Mixed.writeByte] at heap
  ihave world : WithReadPublicHeap names ∅ ∅ Eq reservedMaps protectedState source
      $$ [callAuth tagAuth targetAuth sourceAuth registry taintAuth]
  · simp only [WithReadPublicHeap, WithPublicHeap, Interp, World, CallResource.World, TagView.Mixed.Views,
      CallResource.Authority, reservedMaps, Maps.empty, names, Guarded.EmptyMain.calls, Guarded.EmptyMain.openCalls,
      Guarded.EmptyMain.protectedTags, Guarded.EmptyMain.publicTags, Guarded.EmptyMain.views, TagView.Mixed.writeByte]
    iframe tables %states %callsRelated %viewInterp callAuth tagAuth targetAuth sourceAuth registry taintAuth heap
  ihave #pointer : PublicScalar.Related names.borrow.tags names.publicCalls
      (.pointer reservedCopyPlace.location reservedCopyPlace.tag)
      (.pointer reservedCopyPlace.location reservedCopyPlace.tag) $$ []
  · isimp only [names, reservedCopyPlace, PublicScalar.Related, PublicScalar.withCalls]
    iframe tag
    exact pure_intro ⟨trivial, trivial⟩
  imodintro
  iexists names
  iframe world pointer
  simp only [names, CallResource.Fragment]
  iframe call

private theorem match_reserved_source (source : Sparse.State)
    (sameHeap : source.heap = protectedState.heap)
    (states : StateRel Eq (heapletProjection source.blocks.layout protectedTags views)
      (callProjection source.blocks.layout calls) protectedState source)
    (callInput : CallResource.Interprets calls source)
    (viewInterp : TagView.Mixed.Interpretation protectedTags views views protectedState source ReadReservedControl)
    (sourceWF : Source.StateWF source) (sourceCopy : source.copy reservedCopyPlace = some ([.poison], conflictedState)) :
    ⊢ |==> ∃ names : Composite.Names,
      WithReadPublicHeap (GF := GF) names ∅ ∅ Eq reservedMaps conflictedState conflictedState ∗
      Results names.borrow.tags names.publicCalls [.poison] [.poison] ∗
      CallResource.Fragment names.borrow.calls protector payload ∗
      ⌜Source.PrimStep Source.CopyBindHead (.copy (.place reservedCopyPlace))
          protectedState (.val [.poison]) conflictedState [] ∧
        Source.PrimStep Source.CopyBindHead (.copy (.place reservedCopyPlace))
          source (.val [.poison]) conflictedState [] ∧
        Source.StateWF conflictedState ∧ Source.StateWF conflictedState ∧
        CallResource.ProtectedAt conflictedState protector writerTag address ∧
        ReadReservedControl conflictedState address writerTag .poison ∧
        conflictedWriter.effective address.2 = ⟨.initialized, .reserved true⟩⌝ := by
  imod (init_reserved_source source sameHeap states callInput viewInterp)
    with ⟨%names, world, #pointer, callFragment⟩
  let accessFrame := CallResource.Fragment (GF := GF) names.borrow.calls protector payload
  have sourceRun := (Source.prim_step_copy_iff Source.HeadBounds.copyBind _ _ _ _ _).mpr
    ⟨_, sourceCopy, rfl, rfl⟩
  have matchStep := match_public_read_from_source names (maps := reservedMaps) (scalar := Eq)
    (targetProgram := ∅) (sourceProgram := ∅)
    Source.HeadBounds.copyBind Source.HeadBounds.copyBind rfl
    prologue_wf sourceWF ⟨_, _, _, sourceRun⟩ accessFrame
  ihave ⟨%vt, %vs, %next, %back, %matched, world, results, call⟩ :=
    matchStep $$ [$world $pointer $callFragment]
  obtain ⟨actual, sourceStep, targetWF, postSourceWF⟩ := matched
  obtain ⟨targetVals, runT, eqT, _⟩ :=
    (Source.prim_step_copy_iff Source.HeadBounds.copyBind _ _ _ _ _).mp actual
  have targetEndpoint : (targetVals, next) = ([.poison], conflictedState) :=
    Option.some.inj (runT.symm.trans reserved_copy)
  cases targetEndpoint
  cases eqT
  obtain ⟨readVals, run, eq, _⟩ := (Source.prim_step_copy_iff Source.HeadBounds.copyBind _ _ _ _ _).mp sourceStep
  have endpoint : (readVals, back) = ([.poison], conflictedState) :=
    Option.some.inj (run.symm.trans sourceCopy)
  cases endpoint
  cases eq
  isimp only [WithReadPublicHeap, WithPublicHeap, Interp, World] at world
  icases world with ⟨⟨#tables, ⟨%state, callWorld, tagWorld⟩, publicCalls, taint⟩, #heap⟩
  ihave ⟨%ensured, callWorld, call⟩ := CallResource.ensuring_access reserved_payload $$ [$callWorld $call]
  isimp only [TagView.Mixed.Views] at tagWorld
  icases tagWorld with ⟨%viewInterp, tags, targetAuth, sourceAuth⟩
  have control : ReadReservedControl conflictedState address writerTag .poison :=
    viewInterp.target.control (kind := .reserved) rfl rfl
  imodintro
  iexists names
  simp only [WithReadPublicHeap, WithPublicHeap, Interp, World, TagView.Mixed.Views]
  iframe tables %state callWorld %viewInterp tags targetAuth sourceAuth publicCalls taint heap results call
  exact pure_intro ⟨actual, sourceStep, targetWF, postSourceWF, ensured.2.1, control, rfl⟩

theorem match_conflicts_represented_reserved :
    ⊢ |==> ∃ names : Composite.Names,
      WithReadPublicHeap (GF := GF) names ∅ ∅ Eq reservedMaps conflictedState conflictedState ∗
      Results names.borrow.tags names.publicCalls [.poison] [.poison] ∗
      CallResource.Fragment names.borrow.calls protector payload ∗
      ⌜Source.PrimStep Source.CopyBindHead (.copy (.place reservedCopyPlace))
          protectedState (.val [.poison]) conflictedState [] ∧
        Source.PrimStep Source.CopyBindHead (.copy (.place reservedCopyPlace))
          conflictedState (.val [.poison]) conflictedState [] ∧
        Source.StateWF conflictedState ∧ Source.StateWF conflictedState ∧
        CallResource.ProtectedAt conflictedState protector writerTag address ∧
        ReadReservedControl conflictedState address writerTag .poison ∧
        conflictedWriter.effective address.2 = ⟨.initialized, .reserved true⟩⌝ :=
  match_reserved_source conflictedState rfl reserved_related
    (read_calls (maps := reservedMaps) reserved_read
      CallResource.Simulation.Guarded.EmptyMain.call_interpretation)
    reserved_views conflicted_wf conflicted_copy

theorem match_changes_represented_source :
    ⊢ |==> ∃ names : Composite.Names,
      WithReadPublicHeap (GF := GF) names ∅ ∅ Eq reservedMaps conflictedState conflictedState ∗
      Results names.borrow.tags names.publicCalls [.poison] [.poison] ∗
      CallResource.Fragment names.borrow.calls protector payload ∗
      ⌜Source.PrimStep Source.CopyBindHead (.copy (.place reservedCopyPlace))
          protectedState (.val [.poison]) conflictedState [] ∧
        Source.PrimStep Source.CopyBindHead (.copy (.place reservedCopyPlace))
          protectedState (.val [.poison]) conflictedState [] ∧
        conflictedState.blocks address.1 ≠ protectedState.blocks address.1 ∧
        Source.StateWF conflictedState ∧ Source.StateWF conflictedState ∧
        CallResource.ProtectedAt conflictedState protector writerTag address ∧
        ReadReservedControl conflictedState address writerTag .poison ∧
        conflictedWriter.effective address.2 = ⟨.initialized, .reserved true⟩⌝ := by
  have changed : conflictedState.blocks address.1 ≠ protectedState.blocks address.1 := by
    intro eq
    have trees : conflictedTree = oldTree := Option.some.inj eq
    have writers := congrArg (fun tree : Sparse.Tree => (tree[1]?).map (fun item => item.effective address.2)) trees
    change some (LazyPermission.mk .initialized (.reserved true)) =
      some (LazyPermission.mk .initialized (.reserved false)) at writers
    cases writers
  imod (match_reserved_source (GF := GF) protectedState rfl
    CallResource.Simulation.Guarded.EmptyMain.state_related
    CallResource.Simulation.Guarded.EmptyMain.call_interpretation
    reserved_prologue_views prologue_wf reserved_copy)
    with ⟨%names, world, results, frame, %physical⟩
  obtain ⟨target, source, wt, ws, protector, control, entry⟩ := physical
  imodintro
  iexists names
  iframe world results frame
  exact pure_intro ⟨target, source, changed, wt, ws, protector, control, entry⟩

private theorem copy_slot {threads : List Example18.Thread} {i : Nat} {e : Source.Expr}
    (length : threads.length = 2) (peer : threads[0]? = some (.inr (.val [.integer 41])))
    (atCode : threads[i]? = some (.inl e)) : i = 1 := by
  have inside := (List.getElem?_eq_some_iff.mp atCode).1
  rw [length] at inside
  have nonzero : i ≠ 0 := by
    rintro rfl
    rw [peer] at atCode
    cases atCode
  omega

private theorem copy_start_iff {program : OpenCall.Program} {i : Nat} {next : Example18.Pool} :
    Concurrent.PoolStep (Activation.Step program) copyStart i next ↔ i = 1 ∧ next = copyResult := by
  have selected := Selected.selected_copy_iff (program := program) (frames := [copyLet])
    (pool := copyPool) (i := 1) (place := reservedCopyPlace) (next := next) rfl
  constructor
  · intro step
    have same : i = 1 := by
      cases step with
      | run atCode _ => exact copy_slot rfl rfl atCode
    subst i
    obtain ⟨v, state, head, rfl⟩ := selected.mp step
    obtain ⟨value, actual, shape, _⟩ :=
      (Source.prim_step_copy_iff (Callee.bounds program) _ _ _ _ _).mp head
    cases Option.some.inj (actual.symm.trans reserved_copy)
    cases Expr.val.inj shape
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact selected.mpr ⟨[.poison], conflictedState,
      (Source.prim_step_copy_iff (Callee.bounds program) _ _ _ _ _).mpr ⟨_, reserved_copy, rfl, rfl⟩,
      rfl⟩

private theorem copy_result_iff {program : OpenCall.Program} {i : Nat} {next : Example18.Pool} :
    Concurrent.PoolStep (Activation.Step program) copyResult i next ↔ i = 1 ∧ next = copyDone := by
  have selected := Guarded.External.Frame.selected_return_iff (program := program) copyLet []
    (p := copyPool.replace 1 (.inr (.val [.poison])) conflictedState) (i := 1)
    (next := next) (r := .val [.poison]) rfl
  have output :
      Guarded.External.Frame.fillPool [] 1
        ((copyPool.replace 1 (.inr (.val [.poison])) conflictedState).replace 1
          (asThread (copyLet.tail.bindResult copyLet.binder (.val [.poison]))) conflictedState) = copyDone := by
    simp [copyDone, copyPool, copyLet, Guarded.External.Frame.fillPool,
      Guarded.External.Frame.fillThread, Concurrent.Pool.replace, asThread, Expr.bindResult,
      Expr.subst, Result.toExpr, Expr.toResult]
  constructor
  · intro step
    have same : i = 1 := by
      cases step with
      | run atCode _ => exact copy_slot rfl rfl atCode
    subst i
    exact ⟨rfl, (selected.mp step).trans output⟩
  · rintro ⟨rfl, done⟩
    exact selected.mpr (done.trans output.symm)

private theorem copy_done_stuck {i : Nat} {e : Source.Expr} :
    copyDone.threads[i]? ≠ some (.inl e) := by
  intro atCode
  have same := copy_slot rfl rfl atCode
  subst i
  cases atCode

private theorem copy_safe (program : OpenCall.Program) :
    Concurrent.PoolSafe (Activation.Step program) copyStart := by
  have closed {pool last : Example18.Pool} {steps : List Nat}
      (run : Concurrent.PoolSteps (Activation.Step program) pool steps last)
      (current : pool = copyStart ∨ pool = copyResult ∨ pool = copyDone) :
      last = copyStart ∨ last = copyResult ∨ last = copyDone := by
    induction run with
    | refl => exact current
    | cons step _ ih =>
      apply ih
      rcases current with rfl | rfl | rfl
      · exact Or.inr (Or.inl (copy_start_iff.mp step).2)
      · exact Or.inr (Or.inr (copy_result_iff.mp step).2)
      · cases step with
        | run atCode _ => exact (copy_done_stuck atCode).elim
  intro _ last run i e atCode
  rcases closed run (.inl rfl) with rfl | rfl | rfl
  · obtain rfl := copy_slot rfl rfl atCode
    have step : Concurrent.PoolStep (Activation.Step program) copyStart 1 copyResult :=
      copy_start_iff.mpr ⟨rfl, rfl⟩
    cases step with
    | run lookup leaf =>
      cases Sum.inl.inj (Option.some.inj (lookup.symm.trans atCode))
      exact ⟨_, _, leaf⟩
  · obtain rfl := copy_slot rfl rfl atCode
    have step : Concurrent.PoolStep (Activation.Step program) copyResult 1 copyDone :=
      copy_result_iff.mpr ⟨rfl, rfl⟩
    cases step with
    | run lookup leaf =>
      cases Sum.inl.inj (Option.some.inj (lookup.symm.trans atCode))
      exact ⟨_, _, leaf⟩
  · exact (copy_done_stuck atCode).elim

/-- A scheduled copy changes the protected reservation underneath a named let.
The next selection binds the actual result, with the parked slot and live
call fragment still present. -/
theorem contextual_copy :
    ⊢ |==> ∃ names : Composite.Names,
      WithReadPublicHeap (GF := GF) names ∅ ∅ Eq reservedMaps copyDone.state copyDone.state ∗
      Results names.borrow.tags names.publicCalls [.poison] [.poison] ∗
      CallResource.Fragment names.borrow.calls
        Guarded.EmptyMain.protector Guarded.EmptyMain.payload ∗
      ⌜Concurrent.PoolSafe (Activation.Step (Program.denote ∅)) copyStart ∧
        Concurrent.PoolSteps (Activation.Step (Program.denote ∅)) copyStart [1, 1] copyDone ∧
        Source.StateWF copyDone.state ∧
        conflictedWriter.effective Guarded.EmptyMain.address.2 = ⟨.initialized, .reserved true⟩ ∧
        copyDone.threads[1]? = some (.inr (.val [.poison])) ∧
        copyDone.threads[0]? = copyStart.threads[0]?⌝ := by
  imod (init_reserved_source protectedState rfl Guarded.EmptyMain.state_related
    Guarded.EmptyMain.call_interpretation reserved_prologue_views)
    with ⟨%names, world, #pointer, call⟩
  have found : copyPool.threads[1]? = some (.inl (.copy (.place reservedCopyPlace))) := rfl
  have safe : Concurrent.PoolSafe (Activation.Step (Program.denote ∅)) copyStart :=
    copy_safe _
  let frame := CallResource.Fragment (GF := GF) names.borrow.calls protector payload
  ihave progressRule := Selected.reducible names (kt := [copyLet]) (ks := [copyLet])
    (target := ∅) (source := ∅) found found rfl prologue_wf safe frame
  isimp only [copyPool] at progressRule
  ihave ⟨%progress, world, _, call⟩ := progressRule $$ [$world $pointer $call]
  obtain ⟨next, actual⟩ := progress
  ihave matchRule := Selected.match_selected names (target := ∅) (source := ∅) found found rfl
    prologue_wf prologue_wf safe actual frame
  isimp only [copyPool] at matchRule
  ihave ⟨%vt, %vs, %back, %matched, world, results, call⟩ := matchRule $$ [$world $pointer $call]
  obtain ⟨shapeT, shapeS, sourceStep, wt, ws⟩ := matched
  obtain ⟨_, targetEndpoint⟩ := copy_start_iff.mp actual
  obtain ⟨_, sourceEndpoint⟩ := copy_start_iff.mp sourceStep
  subst next back
  have resulting (v : Sparse.Value) (h : copyResult = Selected.returned [copyLet] 1 copyPool v copyResult.state) :
      v = [.poison] := by
    have slot := congrArg (fun pool : Example18.Pool => pool.threads[1]?) h
    change some (.inl (.letE (some "byte") (.val [.poison]) (.var "byte")) : Example18.Thread) =
      some (.inl (.letE (some "byte") (.val v) (.var "byte"))) at slot
    injection slot with eq
    cases eq
    rfl
  cases resulting vt shapeT
  cases resulting vs shapeS
  have bindStep := (copy_result_iff (program := Program.denote ∅) (i := 1) (next := copyDone)).mpr ⟨rfl, rfl⟩
  imodintro
  iexists names
  have finalState : copyDone.state = copyResult.state := rfl
  isimp only [finalState]
  iframe world results call
  exact pure_intro ⟨safe, .cons actual (.cons bindStep .refl), wt, rfl, rfl, rfl⟩

end ReservedCopy

private def accessRoot : Node := ⟨[0], none, ⟨.initialized, .active⟩⟩

private def disabledAncestor : Node := ⟨[0, 1], none, ⟨.initialized, .disabled⟩⟩

private def guardedDescendant (perm : Permission) : Node :=
  ⟨[0, 1, 2], some ⟨0, .strong⟩, ⟨.initialized, perm⟩⟩

private def ancestorTree (perm : Permission) : Tree :=
  [accessRoot, disabledAncestor, guardedDescendant perm]

theorem related_read_without_protected_parents :
    ∃ source target : Tree,
      ProtectedWrite.TreeEqual [0] .forwards source target ∧
      (source.applyAccess [0] [0] .read).isSome = true ∧
      target.applyAccess [0] [0] .read = none := by
  refine ⟨ancestorTree .frozen, ancestorTree .disabled, ⟨rfl, ?_⟩, ?_, ?_⟩
  · intro a ha b hb same
    simp only [ancestorTree, List.mem_cons, List.not_mem_nil, _root_.or_false] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first
      | exact ⟨rfl, .refl _⟩
      | exact ⟨rfl, .disabledParent [0, 1]
          ⟨disabledAncestor, by simp [ancestorTree], rfl, ⟨[2], rfl⟩, .initialized⟩
          ⟨disabledAncestor, by simp [ancestorTree], rfl, ⟨[2], rfl⟩, .initialized⟩ rfl⟩
      | cases same
  · simp [Tree.applyAccess, Tree.containsTag, ancestorTree, accessRoot, disabledAncestor, guardedDescendant,
      List.mapM_cons, Node.applyAccess, protectorActive, applyAccessPerm, applyAccessPermInner, afterAccessInit,
      accessRelation, Relation.isLocal]
  · simp [Tree.applyAccess, Tree.containsTag, ancestorTree, accessRoot, disabledAncestor, guardedDescendant,
      List.mapM_cons, Node.applyAccess, protectorActive, applyAccessPerm, applyAccessPermInner, afterAccessInit,
      accessRelation, Relation.isLocal]

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Example
