module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Physical
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Selected.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.Physical
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicScalar.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example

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
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Adequacy
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain (address writerTag rootTag protector written protectedState protectedTags payload)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example
open CallResource.Simulation.Cleanup.EmptyMain (written_wf)

variable {GF : BundledGFunctors.{0, 0, 0}} [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
  [Program.Resource GF] [CallResource.Public.Resource GF] [Taint.Resource GF]

local bi (IProp GF)

private theorem paired_step {names : Composite.Names} {a b : Example18.Pool}
    {afterPost : Assertion GF Phase} (phase : Phase)
    (legal : ∀ {i next}, Concurrent.PoolStep (Activation.Step (Program.denote table)) a i next ↔
      i = 0 ∧ next = b) (present : (b.threads[0]?).isSome = true)
    (same : b.state = a.state) :
    let sim := Sim (Activation.Step (Program.denote table)) (Activation.Step (Program.denote table))
      (world names) (localResources names) afterPost;
    ⊢ ▷ sim (position phase b) -∗ sim (position phase a) := by
  dsimp only
  iintro continuation
  iapply intro_step
  iintro input
  iunfold Input at input
  icases input with ⟨%old, world, owned⟩
  have progress : Concurrent.PoolStep (Activation.Step (Program.denote table)) a 0 b :=
    legal.mpr ⟨rfl, rfl⟩
  have transport :
      world (GF := GF) names (position phase a) ⊢ world names (position phase b) := by
    cases phase <;> simp only [world, position, Copy.Selected.world, same] <;> exact entails_refl
  ihave world := transport $$ world
  have transportOwned :
      localResources (GF := GF) names (position phase a) ⊢ localResources names (position phase b) := by
    cases phase <;> exact entails_refl
  ihave owned := transportOwned $$ owned
  imodintro
  iunfold Advance
  iunfold Select
  isplitr
  · exact pure_intro ⟨b, progress⟩
  · iintro %next %actual
    have endpoint := (legal.mp actual).2
    subst next
    imodintro
    iunfold Matched
    iexists phase, a, b
    isplitr [world owned continuation]
    · exact pure_intro ⟨replay_refl, progress⟩
    · inext
      isplitr [continuation]
      · iunfold Input
        have ready : Concurrent.PoolSafe (Activation.Step (Program.denote table)) b ∧
            (b.threads[0]?).isSome = true ∧ (b.threads[0]?).isSome = true :=
          ⟨replay_safe (replay_single progress) old.1, present, present⟩
        dsimp only [Position.after, position]
        iframe %ready world owned
      · dsimp only [Position.after, position]
        iexact continuation

private theorem paired_code {names : Composite.Names} {a b : Example18.Pool} (phase : Phase)
    (legal : ∀ {i next}, Concurrent.PoolStep (Activation.Step (Program.denote table)) a i next ↔
      i = 0 ∧ next = b) (present : (b.threads[0]?).isSome = true) (same : b.state = a.state) :
    ⊢ ▷ simulation (GF := GF) names (position phase b) -∗ simulation names (position phase a) :=
  paired_step phase legal present same

private theorem done_sim (names : Composite.Names) (dead : CallResource.Public.Dead done.state done.state protector) :
    ⊢ Results (GF := GF) names.borrow.tags names.publicCalls [.integer 0] [.integer 0] -∗
      simulation names (position .closed done) := by
  iintro results
  iunfold simulation
  iapply intro_post
  iintro input
  iunfold Input at input
  icases input with ⟨_, world, owned⟩
  imodintro
  isimp only [localResources, position] at owned
  dsimp only [post, position]
  iframe world results owned
  exact pure_intro ⟨rfl, rfl, rfl, rfl, Cleanup.EmptyMain.closed_wf, Cleanup.EmptyMain.closed_wf, dead⟩

private theorem close_sim (names : Composite.Names) :
    ⊢ Results (GF := GF) names.borrow.tags names.publicCalls [.integer 0] [.integer 0] -∗
      simulation names (position .published atClose) := by
  iintro results
  iunfold simulation
  iapply intro_step
  iintro input
  iunfold Input at input
  icases input with ⟨%prior, world, owned⟩
  isimp only [world, position, Copy.Selected.world] at world
  icases world with ⟨%wf, world⟩
  isimp only [localResources, position, publishedResources] at owned
  icases owned with ⟨call, #caller⟩
  obtain ⟨cover, shape, stable⟩ := Cleanup.EmptyMain.close_snapshot
  have closeState : atClose.state = written 0 := rfl
  isimp only [closeState] at world
  have closeRule := end_published_call (GF := GF) names (maps := postMaps)
    (target := table) (source := table) (scalar := Eq) (payload := payload)
    rfl rfl rfl cover shape stable stable wf.1 wf.2
    (iprop(Results names.borrow.tags names.publicCalls [.integer 0] [.integer 0] ∗ caller names))
  imod closeRule $$ [$world $call $results $caller] with ⟨%progress, matchClose⟩
  obtain ⟨next, targetClose⟩ := progress
  have targetEdge : Concurrent.PoolStep (Activation.Step (Program.denote table)) atClose 0
      (atClose.replace 0 (.inl (OpenCall.seq (.val [.poison]) (.val [.integer 0]))) next) :=
    .run rfl (Callee.literal_end_call_iff.mpr ⟨targetClose, rfl⟩)
  imodintro
  iunfold Advance
  iunfold Select
  isplitr
  · exact pure_intro ⟨_, targetEdge⟩
  · iintro %targetNext %actual
    have selected : Concurrent.PoolStep (Activation.Step (Program.denote table)) atClose 0 targetNext := actual
    have endpoint := (close_iff.mp selected).2
    subst targetNext
    have observed : SuffixStep (written 0) (exit protector) (.inl afterExit) Cleanup.EmptyMain.closed := by
      cases selected with
      | run lookup leaf =>
        cases Sum.inl.inj (Option.some.inj lookup)
        exact (Callee.literal_end_call_iff.mp leaf).1
    imod matchClose $$ %Cleanup.EmptyMain.closed %(.inl afterExit : Thread) %observed with
      ⟨%backState, %matched, world, results, #caller⟩
    obtain ⟨_, sourceClose, dead, wt, ws, _⟩ := matched
    have eq := Cleanup.EmptyMain.close_canonical sourceClose
    subst backState
    have sourceEdge : Concurrent.PoolStep (Activation.Step (Program.denote table)) atClose 0 closeResult :=
      .run rfl (Callee.literal_end_call_iff.mpr ⟨sourceClose, rfl⟩)
    ihave resume : simulation names (position .closed closeResult) $$ [results]
    · iapply (paired_code (names := names) .closed return_iff rfl rfl) $$ [results]
      inext
      iapply (done_sim names dead) $$ results
    imodintro
    iunfold Matched
    iexists Phase.closed, atClose, closeResult
    isplitr [world resume]
    · exact pure_intro ⟨replay_refl, sourceEdge⟩
    · inext
      isplitr [resume]
      · iunfold Input
        dsimp only [Position.after, position, world, Copy.Selected.world, localResources,
          closedMaps, closeResult, WriteCopy.Example.singleton]
        have safe : Concurrent.PoolSafe (Activation.Step (Program.denote table)) closeResult :=
          replay_safe (replay_single sourceEdge) prior.1
        have present : (closeResult.threads[0]?).isSome = true := rfl
        have both := And.intro wt ws
        iframe %both world caller
        exact pure_intro ⟨safe, present, present⟩
      · dsimp only [Position.after, position]
        isimp only [simulation, position] at resume
        iexact resume

private theorem returned_bytes {v : Sparse.Value}
    (eq : bound = Copy.Selected.returned [copyLet] 0 hole v bound.state) : v = [.integer 0] := by
  have selected := congrArg (fun pool : Example18.Pool => pool.threads[0]?) eq
  change some (.inl (.letE (some "loaded") (.val [.integer 0]) (closeCode (.var "loaded"))) : Example18.Thread) =
    some (.inl (.letE (some "loaded") (.val v) (closeCode (.var "loaded")))) at selected
  injection selected with same
  cases same
  rfl

private theorem copy_sim (names : Composite.Names) :
    ⊢ PublicScalar.Related (GF := GF) names.borrow.tags names.publicCalls
      (.pointer place.location place.tag) (.pointer place.location place.tag) -∗
      simulation names (position .published atCopy) := by
  have openCopy :
      (world (GF := GF) names (position .published atCopy) ∗ localResources names (position .published atCopy)) ⊢
      ⌜Source.StateWF hole.state ∧ Source.StateWF hole.state⌝ ∗
        WithReadPublicHeap names table table Eq postMaps hole.state hole.state ∗ publishedResources names := by
    dsimp only [world, position, Copy.Selected.world, localResources, atCopy, fillPool]
    iintro ⟨⟨wf, heap⟩, own⟩
    iframe wf heap own
  have closeCopy (next back : Example18.Pool) :
      (⌜Source.StateWF next.state ∧ Source.StateWF back.state⌝ ∗
        WithReadPublicHeap (GF := GF) names table table Eq postMaps next.state back.state ∗ publishedResources names) ⊢
      world names ⟨.published, 0, next, back⟩ ∗ localResources names ⟨.published, 0, next, back⟩ := by
    dsimp only [world, Copy.Selected.world, localResources]
    iintro ⟨wf, heap, own⟩
    iframe wf heap own
  have found : hole.threads[0]? = some (.inl (.copy (.place place))) := rfl
  iintro #pointer
  iunfold simulation
  dsimp only [position, atCopy]
  iapply (Copy.Selected.guarded_copy_with (maps := postMaps) (scalar := Eq)
    names found found rfl .published (publishedResources names) (world names) (localResources names)
    (post names) openCopy closeCopy) $$ pointer []
  iintro %vt %vs %next %back %matched results
  obtain ⟨_, targetEnd⟩ := copy_iff.mp matched.2.2.1
  obtain ⟨_, sourceEnd⟩ := copy_iff.mp matched.2.2.2
  subst next back
  obtain rfl := returned_bytes matched.1
  obtain rfl := returned_bytes matched.2.1
  inext
  ihave bindRule := paired_code (GF := GF) (names := names) .published bind_iff rfl rfl
  isimp only [simulation, position] at bindRule
  iapply bindRule $$ [results]
  inext
  ihave terminal := close_sim names $$ results
  isimp only [simulation, position] at terminal
  iexact terminal

private theorem call_map :
    Guarded.EmptyMain.calls = preMaps.calls := by
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  change get? Guarded.EmptyMain.calls k = get? (callEntry protector payload) k
  by_cases same : protector = k <;>
    simp [Guarded.EmptyMain.calls, Guarded.EmptyMain.openCalls, callEntry, same,
      Iris.Std.LawfulPartialMap.get?_insert]

private theorem separated :
    TagView.Mixed.PrivateSeparated preMaps.tags preMaps.target writerTag address.1 := by
  intro other bytes apart found
  have key : (writerTag, address.1) ≠ (other, address.1) :=
    fun equal => apart (congrArg Prod.fst equal).symm
  change get? (Iris.Std.insert (∅ : HeapView.Map) (writerTag, address.1)
    (TagView.Mixed.byteAt address.2 .poison)) (other, address.1) = some bytes at found
  rw [Iris.Std.get?_insert_ne key, Iris.Std.get?_empty] at found
  contradiction

private theorem ensures : CallResource.Ensures payload writerTag address :=
  ⟨entries, rfl, rfl⟩

private theorem store_leaf_of (step : Concurrent.PoolStep (Activation.Step (Program.denote table)) atStore 0 discard) :
    Activation.Step (Program.denote table) protectedState writeCode
      (.inl (OpenCall.seq (.val [.poison]) copyCode)) (written 0) := by
  cases step with
  | run spot leaf =>
    cases Sum.inl.inj (Option.some.inj spot)
    exact leaf

private theorem store_sim (names : Composite.Names) :
    ⊢ simulation (GF := GF) names (position .ready atStore) := by
  iunfold simulation
  iapply intro_step
  iintro input
  iunfold Input at input
  icases input with ⟨%prior, world, owned⟩
  isimp only [world, position, WithPublicHeap, Interp] at world
  icases world with ⟨⟨#tables, world, registry, taint⟩, #heap⟩
  isimp only [localResources, position] at owned
  icases owned with ⟨call, writer, #caller⟩
  let kept : IProp GF := iprop(PublicFrame names table table preMaps atStore.state atStore.state ∗ caller names)
  ihave retained : kept $$ [registry taint]
  · simp only [kept, PublicFrame]
    iframe tables registry taint heap caller
  have atCode : atStore.threads[0]? =
      some (.inl (OpenCall.seq (.write (.place ⟨address, writerTag, 1⟩) (.val [.integer 0])) copyCode)) := rfl
  imod (selected_write (names := names.borrow) (table := preMaps.calls) (scalar := Eq)
    (tags := preMaps.tags) (mt := preMaps.target) (ms := preMaps.source)
    (targetProgram := Program.denote table) (sourceProgram := Program.denote table)
    prior.1 (.refl : Concurrent.PoolSteps _ atStore [] atStore) atCode atCode ensures separated separated kept)
    $$ [$world $call $writer $retained] with ⟨progress, handle⟩
  imodintro
  iunfold Advance
  iunfold Select
  isplitl [progress]
  · dsimp only [position]
    iexact progress
  · iintro %next %actual
    imod handle $$ %next %actual with ⟨%back, %matched, active, call, writer, retained⟩
    obtain ⟨_, et⟩ := store_iff.mp actual
    obtain ⟨_, es⟩ := store_iff.mp matched.1
    subst next back
    have actT := store_leaf_of actual
    have actS := store_leaf_of matched.1
    have lookupWrite (value : Sparse.Scalar) :
        TagView.Mixed.writeByte preMaps.target writerTag address value = writerView writerTag address value := by
      simp only [preMaps, writerMaps, writerView, TagView.Mixed.writeByte, Iris.Std.LawfulPartialMap.insert_insert_same]
    have sameViews : preMaps.source = preMaps.target := rfl
    let activeMaps := writerMaps { base with tags := TagView.Mixed.activateKind base.tags writerTag }
      protector entries writerTag address (.integer 0) (.integer 0)
    have activeIndices :
        World (GF := GF) names.borrow Eq preMaps.calls (TagView.Mixed.activateKind preMaps.tags writerTag)
          (TagView.Mixed.writeByte preMaps.target writerTag address (.integer 0))
          (TagView.Mixed.writeByte preMaps.source writerTag address (.integer 0)) discard.state discard.state =
        World names.borrow Eq activeMaps.calls activeMaps.tags activeMaps.target activeMaps.source
          (written 0) (written 0) := by
      rw [sameViews, lookupWrite]
      rfl
    isimp only [activeIndices] at active
    dsimp only [activeMaps] at *
    ihave #value : PublicScalar.Related names.borrow.tags names.publicCalls (.integer 0) (.integer 0) $$ []
    · simp only [PublicScalar.Related, PublicScalar.withCalls]
      exact pure_intro True.intro
    icases retained with ⟨retained, #caller⟩
    ihave publish := publish_after_store names (base := base) (c := protector) (entries := entries)
      (oldT := .poison) (oldS := .poison) actT actS (fun _ => rfl) (caller (GF := GF) names)
    have sameState : atStore.state = protectedState := rfl
    isimp only [sameState, preMaps] at retained
    have payloadEq : payload = writerPayload writerTag entries := rfl
    isimp only [payloadEq] at call
    imod publish $$ [$active $call $writer $retained $value $caller] with
      ⟨readWorld, call, #writerTag, _, #caller⟩
    isimp only [← payloadEq] at call readWorld
    ihave #pointer : PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer place.location place.tag) (.pointer place.location place.tag) $$ []
    · simp only [place, PublicScalar.Related, PublicScalar.withCalls]
      iframe writerTag
      exact pure_intro ⟨True.intro, True.intro⟩
    ihave resumption : simulation names (position .published discard) $$ []
    · iapply (paired_code (names := names) .published discard_iff rfl rfl)
      inext
      iapply copy_sim $$ pointer
    imodintro
    iunfold Matched
    iexists Phase.published, atStore, discard
    isplitr [readWorld call resumption]
    · exact pure_intro ⟨replay_refl, matched.1⟩
    · inext
      isplitr [resumption]
      · iunfold Input
        dsimp only [Position.after, position, world, Copy.Selected.world, localResources, publishedResources,
          postMaps, WriteCopy.Example.discard, WriteCopy.Example.singleton]
        have safe : Concurrent.PoolSafe (Activation.Step (Program.denote table)) discard :=
          replay_safe (replay_single matched.1) prior.1
        have present : (discard.threads[0]?).isSome = true := rfl
        have both := And.intro (written_wf 0) (written_wf 0)
        iframe %both readWorld call caller
        exact pure_intro ⟨safe, present, present⟩
      · dsimp only [Position.after, position]
        isimp only [simulation, position] at resumption
        iexact resumption

/-- One guarded proof covers the actual installed dispatch, protected store,
publication handoff, contextual copy, EndCall and the public return. -/
theorem guarded_sequence (names : Composite.Names) :
    ⊢ simulation (GF := GF) names (position .ready start) := by
  iapply (paired_code (names := names) .ready dispatch_iff rfl rfl)
  inext
  iapply store_sim

theorem pointer_guarded_sequence (names : Composite.Names) :
    ⊢ simulation (GF := GF) names (position .ready pointerStart) := by
  iapply (paired_code (names := names) .ready pointer_dispatch_iff rfl rfl)
  inext
  iapply store_sim

private theorem pointer_frame_resource (names : Composite.Names) :
    ResourceFrame [callerFrame] [callerFrame] (world (GF := GF) names)
      (localResources names) :=
  ⟨fun _ => .rfl, fun _ => .rfl⟩

omit [CallResource.Resource GF] [HeapView.Resource GF] [Program.Resource GF] [Taint.Resource GF] in
private theorem pointer_frame_projection (names : Composite.Names) (p : Position Phase) :
    post (GF := GF) names p ⊢
      framedPost names (fillPosition [callerFrame] [callerFrame] p) := by
  iunfold post
  iintro input
  icases input with ⟨%facts, results, #caller⟩
  iunfold framedPost
  rcases facts with ⟨phaseEq, slotEq, targetEq, sourceEq, wfT, wfS, dead⟩
  iframe results caller
  ipureintro
  have targetFilled :
      (fillPosition [callerFrame] [callerFrame] p).target =
        fillPool [callerFrame] 0 done := by
    dsimp only [fillPosition, Position.after]
    rw [targetEq]
    rw [slotEq]
  have sourceFilled :
      (fillPosition [callerFrame] [callerFrame] p).source =
        fillPool [callerFrame] 0 done := by
    dsimp only [fillPosition, Position.after]
    rw [sourceEq]
    rw [slotEq]
  exact ⟨phaseEq, slotEq, targetFilled, sourceFilled, wfT, wfS, dead⟩

private theorem pointer_canonical : Canonical pointerStart 0 := by
  intro code found
  simp [pointerStart, Example.singleton] at found
  cases found
  rfl

theorem framed_pointer_sequence (names : Composite.Names) :
    ⊢ Sim (Activation.Step (Program.denote table)) (Activation.Step (Program.denote table))
      (world (GF := GF) names) (localResources names) (framedPost names)
      (framedPosition .ready pointerStart) := by
  have transported := Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.transport (target := Program.denote table)
    (source := Program.denote table) (innerPost := post (GF := GF) names)
    (outerPost := framedPost names) (pointer_frame_resource (GF := GF) names)
    (fun p => pointer_frame_projection names p)
  dsimp only [framedPosition]
  iapply transported
  · ipureintro
    exact pointer_canonical
  · exact pointer_guarded_sequence names

/-- Resume the existing framed simulation at its own postcondition, pairing
  the actual caller bind before returning the final observation. `bind_post`
  retains the replay accumulated by that simulation. -/
theorem framed_pointer_return (names : Composite.Names) :
    ⊢ simulation (GF := GF) names (framedPosition .ready pointerStart) := by
  iunfold simulation
  iapply (Guarded.External.bind_post
    (targetStep := Activation.Step (Program.denote table))
    (sourceStep := Activation.Step (Program.denote table))
    (world := world names) (localResources := localResources names)
    (bodyPost := framedPost names) (post := post names)) $$
    %(framedPosition .ready pointerStart) [] []
  · exact framed_pointer_sequence names
  · iintro %q result
    iunfold framedPost at result
    icases result with ⟨%facts, results, #keep⟩
    rcases q with ⟨phase, slot, target, source⟩
    obtain ⟨phaseEq, slotEq, targetEq, sourceEq, _, _, dead⟩ := facts
    dsimp at phaseEq slotEq targetEq sourceEq dead
    subst phase slot target source
    isplitr [results]
    · dsimp only [localResources]
      iexact keep
    · have paired := paired_step (GF := GF) (names := names) (afterPost := post names) .closed
        activation_final_bind_iff rfl rfl
      simp only [position] at paired
      iapply paired
      inext
      have finish := done_sim (GF := GF) names dead
      simp only [simulation, position] at finish
      iapply finish $$ results

theorem scheduled_prologue :
    Concurrent.PoolSteps (Entry.Scheduled.Step (Guarded.EmptyMain.program 0))
        Guarded.EmptyMain.start (List.replicate 9 0) Guarded.EmptyMain.ready ∧
      Concurrent.PoolSteps (Entry.Scheduled.Step (Guarded.EmptyMain.program 10))
        Guarded.EmptyMain.start (List.replicate 9 0) Guarded.EmptyMain.ready :=
  ⟨Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.reach_ready 0,
    Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.reach_ready 10⟩

/-- Allocate the initialized write/copy world. Code at the handoff may
already carry the caller frame; safety and presence refer to those actual pools. -/
theorem initialize_ready {p : Position Phase} (phase : p.phase = .ready)
    (targetState : p.target.state = protectedState)
    (sourceState : p.source.state = protectedState)
    (safe : Concurrent.PoolSafe (Activation.Step (Program.denote table)) p.source)
    (targetPresent : (p.target.threads[p.slot]?).isSome = true)
    (sourcePresent : (p.source.threads[p.slot]?).isSome = true) :
    ⊢ |==> ∃ names : Composite.Names,
      Input (Activation.Step (Program.denote table)) (world (GF := GF) names)
        (localResources names) p := by
  imod (Guarded.EmptyMain.entry_initializes (GF := GF)) with ⟨%borrow, _, input, #root⟩
  isimp only [Input, writeWorld, writerResources, Guarded.EmptyMain.position, Guarded.EmptyMain.ready] at input
  icases input with ⟨_, world, call, writer⟩
  have indices :
      World (GF := GF) borrow Eq Guarded.EmptyMain.calls protectedTags Guarded.EmptyMain.views
        Guarded.EmptyMain.views protectedState protectedState =
      World borrow Eq preMaps.calls preMaps.tags preMaps.target preMaps.source protectedState protectedState := by
    rw [call_map]
    rfl
  isimp only [indices] at world
  imod (Program.init (GF := GF) table table) with ⟨%programs, #tables⟩
  imod (CallResource.Public.init (GF := GF) borrow.calls protectedState protectedState) with ⟨%publicCalls, registry⟩
  imod (Taint.init (GF := GF) protectedState) with ⟨%taintName, taint⟩
  let names : Composite.Names := ⟨programs, borrow, publicCalls, taintName⟩
  have lookup : ∀ loc, (protectedState.heap loc).isSome = true → loc = address := by
    intro loc present
    by_cases same : loc = address
    · exact same
    · simp [protectedState, Entry.retagRoot, Guarded.EmptyMain.opened, Entry.initCall,
        Guarded.EmptyMain.allocated, Entry.Allocation.withCell, Sparse.empty, same] at present
  ihave #heap : PublicHeap.Related names.borrow.tags names.publicCalls
      (heapletProjection protectedState.blocks.layout preMaps.tags preMaps.target)
      (callProjection protectedState.blocks.layout preMaps.calls) protectedState protectedState $$ []
  · iunfold PublicHeap.Related
    isplit
    · exact pure_intro (fun _ => rfl)
    · imodintro
      iintro %loc %present
      obtain rfl := lookup loc present
      ileft
      iapply (PublicScalar.at_of_lookup (target := .poison) (source := .poison) rfl rfl)
      simp only [PublicScalar.Related, PublicScalar.withCalls]
      exact pure_intro True.intro
  imodintro
  iexists names
  dsimp only [Input, world, localResources]
  simp only [phase, targetState, sourceState, WithPublicHeap, Interp, caller, names,
    preMaps, writerMaps, base, Maps.empty]
  try isimp only [preMaps, writerMaps, base, Maps.empty] at world
  try isimp only [preMaps, writerMaps, base, Maps.empty] at heap
  iframe tables world registry taint heap call writer root
  exact pure_intro ⟨safe, targetPresent, sourcePresent⟩

/-- The actual initialized protected writer and the installed tables own one
input to the guarded sequence, with the spare public-root fragment. -/
theorem initialized_sequence :
    ⊢ |==> ∃ names : Composite.Names,
      Input (Activation.Step (Program.denote table)) (world (GF := GF) names)
        (localResources names) (position .ready start) ∗
      simulation names (position .ready start) := by
  imod (initialize_ready (GF := GF) (p := position .ready start) rfl rfl rfl
    source_safe rfl rfl) with ⟨%names, input⟩
  imodintro
  iexists names
  isplitl [input]
  · iexact input
  · exact guarded_sequence names

private def finite_observation : Adequacy.Observation :=
  fun slot target source =>
    slot = 0 ∧
    target.threads[0]? = some (.inr (.val [.integer 0])) ∧
    source.threads[0]? = some (.inr (.val [.integer 0])) ∧
    Source.StateWF target.state ∧ Source.StateWF source.state ∧
    CallResource.Public.Dead target.state source.state protector

private theorem finite_terminal : Adequacy.Terminal
    (Activation.Step (Program.denote table)) finite_observation := by
  intro slot target source next observed edge
  have slotZero := observed.1
  subst slot
  exact returned_stuck observed.2.1 edge

omit [CallResource.Resource GF] [HeapView.Resource GF] [Program.Resource GF] [Taint.Resource GF] in
private theorem finite_projection (names : Composite.Names) (p : Position Phase) :
    post (GF := GF) names p ⊢ ⌜finite_observation p.slot p.target p.source⌝ := by
  dsimp only [post, finite_observation]
  iintro ⟨%facts, _, _⟩
  rcases facts with ⟨_, slot, target, source, wfT, wfS, dead⟩
  ipureintro
  exact ⟨slot, target ▸ rfl, source ▸ rfl, wfT, wfS, dead⟩

theorem framed_replay (GF : BundledGFunctors.{0, 0, 0})
    [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
    [Program.Resource GF] [CallResource.Public.Resource GF] [Taint.Resource GF]
    (safe : Concurrent.PoolSafe (Activation.Step (Program.denote table))
      (fillPool [callerFrame] 0 pointerStart))
    {n : Nat} {last : Example18.Pool} {value : Source.Result}
    (run : Concurrent.PoolSteps (Activation.Step (Program.denote table))
      (fillPool [callerFrame] 0 pointerStart) (List.replicate n 0) last)
    (returned : last.threads[0]? = some (.inr value)) :
    ∃ sourceEnd, Replay (Activation.Step (Program.denote table)) 0
        (fillPool [callerFrame] 0 pointerStart) sourceEnd ∧
      sourceEnd.threads[0]? = some (.inr (.val [.integer 0])) ∧
      Source.StateWF last.state ∧ Source.StateWF sourceEnd.state ∧
      CallResource.Public.Dead last.state sourceEnd.state protector := by
  have init : ⊢ |==> ∃ names : Composite.Names,
      Input (Activation.Step (Program.denote table)) (world (GF := GF) names)
        (localResources names) (framedPosition .ready pointerStart) ∗
      simulation names (framedPosition .ready pointerStart) := by
    imod (initialize_ready (GF := GF) (p := framedPosition .ready pointerStart) rfl rfl rfl
      safe rfl rfl) with ⟨%names, input⟩
    imodintro
    iexists names
    isplitl [input]
    · iexact input
    · exact framed_pointer_return names
  obtain ⟨sourceEnd, replay, progress | observed⟩ := finite_allocated
    (p := framedPosition .ready pointerStart) (observe := finite_observation)
    finite_terminal (fun names p => finite_projection names p) run init
  · obtain ⟨_, edge⟩ := progress
    exact (returned_stuck returned edge).elim
  · obtain ⟨_, _, sourceReturned, wfT, wfS, dead⟩ := observed
    exact ⟨sourceEnd, replay, sourceReturned, wfT, wfS, dead⟩

/-- Finite adequacy eliminates the same installed store/copy/EndCall
simulation. The observed target value is quantified and the guarded postcondition
derives the literal zero. The source suffix comes from that same post, with
both endpoint WFs and dead-protector evidence. -/
theorem finite_return_refinement (GF : BundledGFunctors.{0, 0, 0})
    [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
    [Program.Resource GF] [CallResource.Public.Resource GF] [Taint.Resource GF]
    {schedule : List Nat} {last : Example18.Pool}
    (run : Concurrent.PoolSteps (Activation.Step (Program.denote table)) start schedule last)
    {value : Source.Result}
    (returned : last.threads[0]? = some (.inr value)) :
    ∃ sourceEnd,
      Replay (Activation.Step (Program.denote table)) 0 start sourceEnd ∧
      sourceEnd.threads[0]? = some (.inr (.val [.integer 0])) ∧
      Source.StateWF last.state ∧ Source.StateWF sourceEnd.state ∧
      CallResource.Public.Dead last.state sourceEnd.state protector := by
  obtain ⟨_, shape⟩ := singleton_schedule (p := start) (q := last)
    (by rfl) run
  have repeated : Concurrent.PoolSteps (Activation.Step (Program.denote table)) start
      (List.replicate schedule.length 0) last := shape ▸ run
  have outcome := finite_allocated
    (p := position .ready start) (n := schedule.length) (last := last)
    (targetStep := Activation.Step (Program.denote table))
    (sourceStep := Activation.Step (Program.denote table))
    (observe := finite_observation) finite_terminal
    (fun names p => finite_projection names p) repeated (initialized_sequence (GF := GF))
  obtain ⟨sourceEnd, replay, progress | observed⟩ := outcome
  · obtain ⟨_, edge⟩ := progress
    exact (returned_stuck returned edge).elim
  · obtain ⟨_, targetReturned, sourceReturned, wfT, wfS, dead⟩ := observed
    have valueEq : value = .val [.integer 0] :=
      Sum.inr.inj (Option.some.inj (returned.symm.trans targetReturned))
    subst value
    exact ⟨sourceEnd, replay, sourceReturned, wfT, wfS, dead⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example
