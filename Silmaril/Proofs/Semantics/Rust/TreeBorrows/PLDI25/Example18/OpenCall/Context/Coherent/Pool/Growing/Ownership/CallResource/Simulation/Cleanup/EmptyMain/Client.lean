module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.Physical
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.Physical
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Installed.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms

import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program.Thms
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Heap.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Allocation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicHeap.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.Thms
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicScalar.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicScalar.Thms

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (seq callExpr)
open Example18.PhaseScheduler (runtimePool)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup (PublicWorld writerPayload writerView callEntry publish close free_public)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain
  (address rootTag writerTag protector allocated opened protectedState written oldTree writtenTree write_run
    calls openCalls payload protectedTags views position ready start
    entry_from_world publicArg)
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain
  (suffix_run suffix_return)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program renaming Resource → ProgramResource, Names → ProgramNames
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program
  (denote HasTable TablesAt init function_token lookup)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public renaming Resource → PublicCallResource, init → initRegistry
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public (InterpAt Token Dead Preserves)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public (preserve init_call register take_closed)

open Iris Iris.Algebra Iris.BI Iris.Std.PartialMap
open TagView.Mixed (byteAt writeByte activateKind PrivateSeparated)

attribute [local instance] lexOrd

private theorem only_writer (kinds : TagView.Table) (v : Sparse.Scalar) :
    PrivateSeparated kinds (writerView writerTag address v) writerTag address.1 := by
  intro other bytes apart found
  simp [writerView, writeByte, Iris.Std.LawfulPartialMap.get?_insert, Ne.symm apart, Iris.Std.get?_empty] at found

private theorem rewrite_view (v : Sparse.Scalar) :
    writeByte (writerView writerTag address v) writerTag address (.integer 0) =
      writerView writerTag address (.integer 0) := by
  apply Std.ExtTreeMap.ext_getElem?
  intro key
  change get? (writeByte (writerView writerTag address v) writerTag address (.integer 0)) key =
    get? (writerView writerTag address (.integer 0)) key
  by_cases atWriter : (writerTag, address.1) = key <;> simp [writeByte, writerView, Iris.Std.LawfulPartialMap.get?_insert, atWriter]

private theorem initial_view (v : Sparse.Scalar) :
    writeByte views writerTag address v = writerView writerTag address v := by
  apply Std.ExtTreeMap.ext_getElem?
  intro key
  change get? (writeByte views writerTag address v) key = get? (writerView writerTag address v) key
  by_cases atWriter : (writerTag, address.1) = key <;> simp [writeByte, writerView, views, Iris.Std.LawfulPartialMap.get?_insert, atWriter]

private theorem has_payload : CallResource.Ensures payload writerTag address := ⟨_, rfl, rfl⟩

private theorem original_write (v : Int) :
    Activation.Step (program v) protectedState
      (seq (.write (.place ⟨address, writerTag, 1⟩) (.val [.integer v])) publicArg.toExpr)
      (.inl (seq (.val [.poison]) publicArg.toExpr)) (written v) :=
  Activation.literal_store_step_iff.mpr ⟨rfl, rfl, oldTree, writtenTree, rfl, write_run, rfl⟩

private theorem actual_selected {v : Int} {next : Sparse.State}
    (edge : Activation.Step (program v) protectedState
      (seq (.write (.place ⟨address, writerTag, 1⟩) (.val [.integer v])) publicArg.toExpr)
      (.inl (seq (.val [.poison]) publicArg.toExpr)) next) : next = written v :=
  (Activation.literal_store_deterministic edge (original_write v)).2

section Iris

variable {GF : BundledGFunctors.{0, 0, 0}} [CallResource.Resource GF]
  [TagView.Resource GF] [HeapView.Resource GF]

local bi (IProp GF)

private theorem activate_from_empty (names : Names) :
    ⊢ World (GF := GF) names Eq ∅ ∅ ∅ ∅ Sparse.empty Sparse.empty ==∗
      World (GF := GF) names Eq calls activeTags
        (writerView writerTag address (.integer 0)) (writerView writerTag address (.integer 10))
        (written 0) (written 10) ∗ CallResource.Fragment names.calls protector payload ∗
      Writer names .active address writerTag (.integer 0) (.integer 10) ∗
      TagView.Fragment names.tags rootTag .publicTag := by
  iintro world
  imod (entry_from_world names) $$ world with ⟨_, input, #root⟩
  simp only [Input, writeWorld, writerResources, position, ready] at *
  icases input with ⟨_, world, call, writer⟩
  have applyWrite := match_write (GF := GF) (names := names) (scalar := Eq) (table := calls)
    (call := protector) (tags := protectedTags) (mt := views) (ms := views)
    (targetProgram := program 0) (targetTail := publicArg.toExpr) (targetValue := 0) (t := protectedState)
    (targetOld := .poison) (sourceOld := .poison) has_payload (original_write 10)
    (only_writer protectedTags .poison) (only_writer protectedTags .poison) (iprop(True))
  imod applyWrite $$ [world call writer] with ⟨%next, %effects, world, call, writer, _⟩
  · iframe world call writer
  have determined := actual_selected effects.1
  subst next
  imodintro
  simp only [← initial_view, activeTags]
  iframe world call writer root

private theorem align_world (names : Names) :
    ⊢ World (GF := GF) names Eq calls activeTags
        (writerView writerTag address (.integer 0)) (writerView writerTag address (.integer 10))
        (written 0) (written 10) ∗ CallResource.Fragment names.calls protector payload ∗
      Writer names .active address writerTag (.integer 0) (.integer 10) ==∗
      World names Eq calls activeTags (writerView writerTag address (.integer 0))
        (writerView writerTag address (.integer 0)) (written 0) (written 0) ∗
      CallResource.Fragment names.calls protector payload ∗
      Writer names .active address writerTag (.integer 0) (.integer 0) := by
  simp only [World, CallResource.World, Writer]
  iintro ⟨world, token, selected⟩
  icases world with ⟨%related, calls, views⟩
  icases calls with ⟨%interp, authority⟩
  icases selected with ⟨kind, target, source⟩
  have heap : ∀ loc value, (written 0).heap loc = some value → ∃ v, (written 0).heap loc = some v ∧ value = v :=
    fun _ v lookup => ⟨v, lookup, rfl⟩
  have state : StateRel Eq (heapletProjection (written 0).blocks.layout activeTags
      (writerView writerTag address (.integer 0))) (callProjection (written 0).blocks.layout calls)
        (written 0) (written 0) :=
    ⟨fun _ => rfl, related.blocks, rfl, rfl, rfl, fun loc _ => .inl (heap loc),
      related.live, related.uniqueOwner⟩
  have write := TagView.Mixed.store (GF := GF) (tagName := names.tags) (targetName := names.target)
    (sourceName := names.source) (mt := writerView writerTag address (.integer 0))
    (t := written 0) (old := .integer 10) (kind := .active)
    (only_writer activeTags (.integer 10)) (.inr rfl) align_leaf (iprop(True))
  imod write $$ [views kind source] with ⟨views, kind, source, _⟩
  · iframe views kind source
  have normalized : TagView.Mixed.Views (GF := GF) names.tags names.target names.source activeTags
      (writerView writerTag address (.integer 0))
      (writeByte (writerView writerTag address (.integer 10)) writerTag address (.integer 0))
      (written 0) (written 0) ⊢
    TagView.Mixed.Views names.tags names.target names.source activeTags
      (writerView writerTag address (.integer 0)) (writerView writerTag address (.integer 0))
      (written 0) (written 0) := by
    rw [rewrite_view]
  ihave views := normalized $$ views
  imodintro
  iframe views authority token kind target source
  isplitr []
  · exact pure_intro state
  · exact pure_intro ⟨interp.1, CallResource.interp_after_write align_leaf interp.2⟩

private abbrev protectedEntries : CallResource.ProtectionMap :=
  Iris.Std.insert ∅ address (.ensuringAccess .strongly)

private theorem prepare_publication (names : Names) :
    ⊢ World (GF := GF) names Eq ∅ ∅ ∅ ∅ Sparse.empty Sparse.empty ==∗
      World names Eq (callEntry protector (writerPayload writerTag protectedEntries)) activeTags
        (writerView writerTag address (.integer 0)) (writerView writerTag address (.integer 0))
        (written 0) (written 0) ∗
      CallResource.Fragment names.calls protector (writerPayload writerTag protectedEntries) ∗
      Writer names .active address writerTag (.integer 0) (.integer 0) ∗
      TagView.Fragment names.tags rootTag .publicTag := by
  iintro world
  imod (activate_from_empty names) $$ world with ⟨world, token, writer, #root⟩
  imod align_world names $$ [$world $token $writer] with ⟨world, token, writer⟩
  have table : calls = callEntry protector payload := by
    apply Std.ExtTreeMap.ext_getElem?
    intro k
    change get? calls k = get? (callEntry protector payload) k
    by_cases same : protector = k <;>
      simp [calls, openCalls, callEntry, same,
        Iris.Std.LawfulPartialMap.get?_insert]
  have tokenPayload : payload = writerPayload writerTag
      (Iris.Std.insert ∅ address (.ensuringAccess .strongly)) := rfl
  rw [← tokenPayload, ← table]
  imodintro
  iframe world token writer root

/-- Publish the checked writer and recover its now-empty full call fragment. -/
private theorem publish_from_empty (names : Names) :
    ⊢ World (GF := GF) names Eq ∅ ∅ ∅ ∅ Sparse.empty Sparse.empty ==∗
      PublicWorld (GF := GF) names Eq (callEntry protector ∅) publishedTags (written 0) (written 0) ∗
      CallResource.Fragment names.calls protector ∅ ∗ TagView.Fragment names.tags writerTag .publicTag := by
  iintro world
  imod (prepare_publication names) $$ world with ⟨world, token, writer, _⟩
  imod (publish names (c := protector) (loc := address) (tag := writerTag)
    (entries := protectedEntries) (show (.integer 0 : Sparse.Scalar) = .integer 0 from rfl) (iprop(True))) $$
    [$world $token $writer] with ⟨world, token, #tag, _⟩
  imodintro
  simp only [publishedTags]
  iframe world token tag

private theorem acquire_published :
    ⊢ |==> ∃ names : Names,
      PublicWorld (GF := GF) names Eq (callEntry protector ∅) publishedTags (written 0) (written 0) ∗
      CallResource.Fragment names.calls protector ∅ ∗ TagView.Fragment names.tags writerTag .publicTag := by
  imod (init_empty (GF := GF) Eq) with ⟨%names, world⟩
  imod (publish_from_empty names) $$ world with ⟨world, call, tag⟩
  imodintro
  iexists names
  iframe world call tag

theorem restored_cleanup :
    ⊢ |==> ∃ names : Names,
      ⌜SuffixStep (written 0) (exit protector) (.inl afterExit) closed ∧
        protector ∉ closed.calls ∧ closed.heap = (written 0).heap ∧
        PrefixHead (.free (.place ⟨address, writerTag, 1⟩)) closed (.val [.poison]) freed []⌝ ∗
      PublicWorld (GF := GF) names Eq ∅ publishedTags freed freed ∗
      TagView.Fragment names.tags writerTag .publicTag := by
  imod (acquire_published (GF := GF)) with ⟨%names, world, token, #tag⟩
  imod (close names covering shape (iprop(True))) $$ [world token] with ⟨_, step⟩
  · iframe world token
  imod step $$ %closed %(.inl afterExit : Thread) %close_leaf with ⟨%back, %physical, world, _⟩
  have same := close_canonical physical.2.1
  subst back
  ihave ⟨world, _⟩ := free_public names free_head free_head (iprop(True)) $$ [world]
  · iframe world tag
  imodintro
  iexists names
  simp only [publishedTags]
  iframe world tag
  exact pure_intro ⟨physical.2.1, physical.2.2.1, physical.2.2.2.2.1, free_head⟩

private theorem append {step : OpenCall.LeafStep} {a b c : Example18.Pool} {is js : List Nat}
    (first : Concurrent.PoolSteps step a is b) (next : Concurrent.PoolSteps step b js c) :
    Concurrent.PoolSteps step a (is ++ js) c := by
  induction first with
  | refl => exact next
  | cons choose _ ih => exact .cons choose (ih next)

theorem source_finish (GF : BundledGFunctors.{0, 0, 0}) [CallResource.Resource GF]
    [TagView.Resource GF] [HeapView.Resource GF] :
    ∃ n, Concurrent.PoolSteps (Entry.Scheduled.Step (program 10))
      (checkpoint 10) (List.replicate n 0) stop := by
  apply UPred.pure_soundness (M := IResUR GF)
  apply UPred.bupd_soundness
  imod (restored_cleanup (GF := GF)) with ⟨%names, %effects, world, _⟩
  imodintro
  ipureintro
  have tail := Entry.Scheduled.prefix_run (cleanup_prefix (program 10) effects.1 effects.2.2.2)
  exact ⟨6, append (Entry.Scheduled.prefix_run align_prefix) tail⟩

/-! The guarded finite-return extractor is applied at the actual post-entry
writer call. The physical prologue remains a separate prefix witness. -/
theorem writer_return_adequacy (GF : BundledGFunctors.{0, 0, 0})
    [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF] :
    ∃ sourceEnd sourceResult,
      Replay (Activation.Step (Guarded.EmptyMain.program 10)) 0 Guarded.EmptyMain.ready sourceEnd ∧
      sourceEnd.threads[0]? = some (.inr sourceResult) ∧
      publicObservation publicArg sourceResult ∧
      CallResource.ProtectedAt (Guarded.EmptyMain.stop 0).state protector writerTag address ∧
      CallResource.ProtectedAt sourceEnd.state protector writerTag address := by
  have initial : ⊢ |==> ∃ names : Names,
      Input (Activation.Step (Guarded.EmptyMain.program 10)) (writeWorld (GF := GF) names Eq calls)
        (writerResources names protector payload address writerTag) Guarded.EmptyMain.position ∗
      TagView.Fragment names.tags rootTag .publicTag := by
    imod (Guarded.EmptyMain.entry_initializes (GF := GF)) with
      ⟨%names, _, input, root⟩
    imodintro
    iexists names
    iframe input root
  have atCall : (identitySite "f").callAt Guarded.EmptyMain.position publicArg publicArg := ⟨rfl, rfl⟩
  obtain ⟨sourceEnd, sourceResult, replay, returned, observed, targetLive, sourceLive⟩ :=
    protected_f_finite_return (GF := GF) (scalar := Eq) (calls := calls)
      (call := protector) (payload := payload) (loc := address) (publicLoc := address)
      (tag := writerTag) (publicTag := rootTag) (target := Guarded.EmptyMain.program 0)
      (source := Guarded.EmptyMain.program 10)
      (xt := "arg") (xs := "arg") (kinds := protectedTags) (mt := views) (ms := views)
      (oldT := .poison) (oldS := .poison) (p := Guarded.EmptyMain.position) (n := 4)
      (result := publicArg) has_payload (only_writer protectedTags .poison)
      (only_writer protectedTags .poison) rfl rfl rfl atCall
      (Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.suffix_run 0)
      rfl initial
  exact ⟨sourceEnd, sourceResult, replay, returned, observed, targetLive, sourceLive⟩


private theorem stop_lookup {i : Nat} {e : Source.Expr}
    (found : stop.threads[i]? = some (.inl e)) : False := by
  cases i <;> simp [stop] at found

theorem stop_fixed {table : OpenCall.Program} {schedule : List Nat} {next : Example18.Pool}
    (steps : Concurrent.PoolSteps (Entry.Scheduled.Step table) stop schedule next) :
    schedule = [] ∧ next = stop := by
  cases steps with
  | refl => exact ⟨rfl, rfl⟩
  | cons chosen _ =>
    cases chosen with
    | run selected _ => exact (stop_lookup selected).elim

private theorem stop_safe (table : OpenCall.Program) : Concurrent.PoolSafe (Entry.Scheduled.Step table) stop := by
  intro _ _ run i e found
  obtain ⟨_, rfl⟩ := stop_fixed run
  exact (stop_lookup found).elim

omit [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF] in
theorem source_safe : Concurrent.PoolSafe (Entry.Scheduled.Step (program 10)) start :=
  Entry.Scheduled.prefix_safe (writer_prefix 10) (Entry.Scheduled.prefix_safe align_prefix
    (Entry.Scheduled.prefix_safe (cleanup_prefix _ close_leaf free_head) (stop_safe _)))

omit [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF] in
theorem target_safe : Concurrent.PoolSafe (Entry.Scheduled.Step (program 0)) start :=
  Entry.Scheduled.prefix_safe (writer_prefix 0)
    (Entry.Scheduled.prefix_safe (cleanup_prefix _ close_leaf free_head) (stop_safe _))

omit [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF] in
theorem sample_target :
    Concurrent.PoolSteps (Entry.Scheduled.Step (program 0)) start (List.replicate 18 0) stop :=
  append (Entry.Scheduled.prefix_run (writer_prefix 0))
    (Entry.Scheduled.prefix_run (cleanup_prefix _ close_leaf free_head))

private theorem denote_entry (value : Int) : denote (entryTable value) = program value := by
  funext name
  by_cases mainName : name = "main"
  · subst name
    rfl
  by_cases writerName : name = "f"
  · subst name
    rfl
  simp [denote, entryTable, program, Guarded.EmptyMain.program, mainName, writerName,
    Ne.symm mainName, Ne.symm writerName]

omit [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF] in
private theorem owned_writer_paths [ProgramResource GF] (name : GName) (value : Int) :
    HasTable (GF := GF) name (entryTable value) ⊢
      ⌜Concurrent.PoolSteps (Entry.Scheduled.Step (program value)) start (List.replicate 13 0)
          (writerResult value) ∧
        Concurrent.PoolSteps (Entry.Scheduled.Step (program value)) start (List.replicate 14 0)
          (checkpoint value)⌝ := by
  iintro #owned
  ihave #mainFn := function_token (name := name)
    (show denote (entryTable value) "main" = some (main value) by rfl) $$ owned
  ihave #writerFn := function_token (name := name)
    (show denote (entryTable value) "f" =
      some (Guarded.EmptyMain.callee value) by rfl) $$ owned
  ihave %foundMain := lookup $$ owned mainFn
  ihave %foundWriter := lookup $$ owned writerFn
  rw [← denote_entry value]
  exact pure_intro ⟨Entry.Scheduled.prefix_run (writer_result_prefix value foundMain foundWriter),
    Entry.Scheduled.prefix_run (writer_prefix_of_lookup value foundMain foundWriter)⟩

omit [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF] in
private theorem owned_prefix [ProgramResource GF] (name : GName) (value : Int) :
    HasTable (GF := GF) name (entryTable value) ⊢
      ⌜Concurrent.PoolSteps (Entry.Scheduled.Step (program value)) start (List.replicate 14 0)
        (checkpoint value)⌝ := by
  iintro #owned
  ihave %paths := owned_writer_paths name value $$ owned
  exact pure_intro paths.2

/-- Use the owned entry and writer functions to dispatch from empty main through
both protected stores, then carry those same program resources through cleanup. -/
theorem restored_cleanup_with_tables [ProgramResource GF] :
    ⊢ |==> ∃ installed : ProgramNames, ∃ names : Names,
      TablesAt installed (entryTable 0) (entryTable 10) ∗
      ⌜Concurrent.PoolSteps (Entry.Scheduled.Step (program 0)) start (List.replicate 14 0) (checkpoint 0) ∧
        Concurrent.PoolSteps (Entry.Scheduled.Step (program 10)) start (List.replicate 14 0) (checkpoint 10) ∧
        SuffixStep (written 0) (exit protector) (.inl afterExit) closed ∧
        PrefixHead (.free (.place ⟨address, writerTag, 1⟩)) closed (.val [.poison]) freed []⌝ ∗
      PublicWorld (GF := GF) names Eq ∅ publishedTags freed freed ∗
      TagView.Fragment names.tags writerTag .publicTag := by
  imod (init (GF := GF) (entryTable 0) (entryTable 10)) with ⟨%installed, #target, #source⟩
  ihave %targetPrefix := owned_prefix installed.target 0 $$ target
  ihave %sourcePrefix := owned_prefix installed.source 10 $$ source
  imod (restored_cleanup (GF := GF)) with ⟨%names, %effects, world, tag⟩
  imodintro
  iexists installed, names
  iunfold TablesAt
  iframe target source world tag
  exact pure_intro ⟨targetPrefix, sourcePrefix, effects.1, effects.2.2.2⟩

omit [TagView.Resource GF] [HeapView.Resource GF] in
private theorem empty_registry_through_writer [PublicCallResource GF] (registry calls : GName) :
    InterpAt (GF := GF) registry calls ∅ Sparse.empty Sparse.empty ⊢
      InterpAt registry calls ∅ (written 0) (written 0) := by
  iintro interpretation
  have entryFrame : Preserves Sparse.empty allocated := ⟨Nat.le_refl _, Or.inr⟩
  ihave interpretation := preserve entryFrame entryFrame $$ interpretation
  have targetOpen : Entry.Head (program 0) .initCall allocated (.val [.callId protector]) opened [] :=
    .initCallIS allocated
  have sourceOpen : Entry.Head (program 10) .initCall allocated (.val [.callId protector]) opened [] :=
    .initCallIS allocated
  ihave interpretation := init_call targetOpen sourceOpen $$ interpretation
  have writerFrame : Preserves opened (written 0) := ⟨Nat.le_refl _, Or.inr⟩
  ihave interpretation := preserve writerFrame writerFrame $$ interpretation
  iexact interpretation

/-- Register the installed writer after publication, then consume its empty
call fragment at the actual paired close. -/
theorem public_call_lifecycle [ProgramResource GF] [PublicCallResource GF] :
    ⊢ |==> ∃ installed : ProgramNames, ∃ names : Names, ∃ registry : GName,
      TablesAt installed (entryTable 0) (entryTable 10) ∗
      InterpAt (GF := GF) registry names.calls (Iris.Std.insert ∅ protector ()) closed closed ∗
      Token registry protector ∗ PublicWorld names Eq ∅ publishedTags closed closed ∗
      ⌜Concurrent.PoolSteps (Entry.Scheduled.Step (program 0)) start (List.replicate 15 0) afterClose ∧
        Concurrent.PoolSteps (Entry.Scheduled.Step (program 10)) start (List.replicate 17 0) afterClose ∧
        Dead closed closed protector⌝ := by
  imod (init (GF := GF) (entryTable 0) (entryTable 10)) with ⟨%installed, #target, #source⟩
  ihave %targetPrefix := owned_prefix installed.target 0 $$ target
  ihave %sourcePrefix := owned_prefix installed.source 10 $$ source
  imod (acquire_published (GF := GF)) with ⟨%names, world, emptyCall, _⟩
  imod (initRegistry (GF := GF) names.calls Sparse.empty Sparse.empty) with ⟨%registry, interpretation⟩
  ihave interpretation := empty_registry_through_writer registry names.calls $$ interpretation
  imod (register (table := (∅ : CallResource.Calls Unit)) (c := protector) (by rfl) (iprop(True))) $$ [interpretation emptyCall] with
    ⟨interpretation, #publicToken, _⟩
  · iframe interpretation emptyCall
  have issued : protector < (written 0).nextCall := by decide
  ihave ⟨call, interpretation, %dead⟩ :=
    take_closed close_leaf close_leaf issued issued $$ interpretation publicToken
  imod (close names covering shape (iprop(True))) $$ [$world $call] with ⟨_, step⟩
  imod step $$ %closed %(.inl afterExit : Thread) %close_leaf with ⟨%back, %physical, world, _⟩
  have same := close_canonical physical.2.1
  subst back
  imodintro
  iexists installed, names, registry
  iunfold TablesAt
  iframe target source interpretation publicToken world
  have closeT := Concurrent.PoolSteps.cons (close_selected (program 0) close_leaf) .refl
  have closeS := Concurrent.PoolSteps.cons (close_selected (program 10) physical.2.1) .refl
  have alignedSource := Entry.Scheduled.prefix_run align_prefix
  exact pure_intro ⟨append targetPrefix closeT, append sourcePrefix (append alignedSource closeS), dead⟩

/-- Start the composite at empty main and use the same names at the actual
installed-program close endpoints, including the public token's dead evidence. -/
theorem composite_close [ProgramResource GF] [PublicCallResource GF] [Taint.Resource GF] :
    ⊢ |==> ∃ names : Composite.Names,
      Composite.Interp (GF := GF) names (entryTable 0) (entryTable 10) Eq
        { Composite.Maps.empty with tags := publishedTags, publicCalls := Iris.Std.insert ∅ protector () }
        afterClose.state afterClose.state ∗
      Token names.publicCalls protector ∗
      ⌜Concurrent.PoolSteps (Entry.Scheduled.Step (denote (entryTable 0))) start
          (List.replicate 15 0) afterClose ∧
        Concurrent.PoolSteps (Entry.Scheduled.Step (denote (entryTable 10))) start
          (List.replicate 17 0) afterClose ∧ Dead afterClose.state afterClose.state protector⌝ := by
  imod (Composite.init (GF := GF) (entryTable 0) (entryTable 10) Eq) with ⟨%names, interpretation⟩
  isimp only [Composite.Interp, Composite.Maps.empty, TablesAt] at interpretation
  icases interpretation with ⟨⟨#target, #source⟩, world, registry, taint⟩
  ihave %targetPrefix := owned_prefix names.programs.target 0 $$ target
  ihave %sourcePrefix := owned_prefix names.programs.source 10 $$ source
  imod (publish_from_empty names.borrow) $$ world with ⟨world, emptyCall, tag⟩
  ihave registry := empty_registry_through_writer names.publicCalls names.borrow.calls $$ registry
  imod (register (table := (∅ : CallResource.Calls Unit)) (c := protector) (by rfl) (iprop(True))) $$
    [registry emptyCall] with ⟨registry, #publicToken, _⟩
  · iframe registry emptyCall
  ihave taint : Taint.InterpAt names.taint ∅ (written 0) $$ [taint]
  · iapply Taint.empty_at $$ taint
  let maps : Composite.Maps :=
    { Composite.Maps.empty with
      calls := callEntry protector ∅
      tags := publishedTags
      publicCalls := Iris.Std.insert ∅ protector () }
  ihave combined : Composite.Interp names (entryTable 0) (entryTable 10) Eq maps (written 0) (written 0) $$
      [world registry taint]
  · simp only [Composite.Interp, maps, Composite.Maps.empty, TablesAt]
    iunfold PublicWorld at world
    iframe target source world registry taint
  have issued : protector < (written 0).nextCall := by decide
  imod (Composite.end_call names (maps := maps) rfl rfl rfl covering shape issued issued (iprop(True))) $$
    [combined] with ⟨_, continuation⟩
  · iframe combined publicToken
  imod continuation $$ %closed %(.inl afterExit : Thread) %close_leaf with
    ⟨%back, %edges, combined, #publicToken, _⟩
  have same := close_canonical edges.2.1
  subst back
  imodintro
  iexists names
  isimp only [maps, Composite.Maps.empty] at combined
  simp only [afterClose, Composite.Maps.empty]
  iframe combined publicToken
  rw [denote_entry 0, denote_entry 10]
  have targetStep := Concurrent.PoolSteps.cons (close_selected (program 0) close_leaf) .refl
  have sourceStep := Concurrent.PoolSteps.cons (close_selected (program 10) edges.2.1) .refl
  exact pure_intro ⟨append targetPrefix targetStep,
    append sourcePrefix (append (Entry.Scheduled.prefix_run align_prefix) sourceStep), edges.2.2⟩

/-- Relate the public pointer actually returned by both installed writers,
then publish the aligned byte and recover its resource-valued observation. -/
theorem composite_publication_heap [ProgramResource GF] [PublicCallResource GF] [Taint.Resource GF] :
    ⊢ |==> ∃ names : Composite.Names,
      Composite.WithPublicHeap (GF := GF) names (entryTable 0) (entryTable 10) Eq
        { Composite.Maps.empty with calls := callEntry protector ∅, tags := publishedTags }
        (written 0) (written 0) ∗
      CallResource.Fragment names.borrow.calls protector ∅ ∗
      PublicScalar.Related names.borrow.tags names.publicCalls (.pointer address rootTag) (.pointer address rootTag) ∗
      PublicScalar.At names.borrow.tags names.publicCalls (written 0) (written 0) address ∗
      ⌜Concurrent.PoolSteps (Entry.Scheduled.Step (denote (entryTable 0))) start
          (List.replicate 13 0) (writerResult 0) ∧
        Concurrent.PoolSteps (Entry.Scheduled.Step (denote (entryTable 10))) start
          (List.replicate 13 0) (writerResult 10) ∧
        Concurrent.PoolSteps (Entry.Scheduled.Step (denote (entryTable 10))) start
          (List.replicate 16 0) (checkpoint 0) ∧
        rootTag < (written 0).nextTag ∧
        ∃ value : Sparse.Scalar, (written 0).heap address = some value ∧
          PublicScalar.Observation (.integer 0) value⌝ := by
  imod (Composite.init_public_heap (GF := GF) (entryTable 0) (entryTable 10) Eq) with ⟨%names, interpretation⟩
  iunfold Composite.WithPublicHeap at interpretation
  icases interpretation with ⟨interpretation, _⟩
  isimp only [Composite.Interp, Composite.Maps.empty, TablesAt] at interpretation
  icases interpretation with ⟨⟨#target, #source⟩, world, registry, taint⟩
  ihave %targetPaths := owned_writer_paths names.programs.target 0 $$ target
  ihave %sourcePaths := owned_writer_paths names.programs.source 10 $$ source
  imod (prepare_publication names.borrow) $$ world with ⟨world, call, writer, #root⟩
  ihave registry := empty_registry_through_writer names.publicCalls names.borrow.calls $$ registry
  ihave taint : Taint.InterpAt names.taint ∅ (written 0) $$ [taint]
  · iapply Taint.empty_at $$ taint
  let maps : Composite.Maps := { Composite.Maps.empty with tags := activeTags }
  let before := { maps with
    calls := callEntry protector (writerPayload writerTag protectedEntries)
    target := writerView writerTag address (.integer 0)
    source := writerView writerTag address (.integer 0) }
  have privateByte : (heapletProjection (written 0).blocks.layout before.tags before.target).privateAt
      (callProjection (written 0).blocks.layout before.calls) address :=
    CallResource.Simulation.Cleanup.writer_is_private (by rfl) has_payload
  ihave #privateHeap : PublicHeap.Related names.borrow.tags names.publicCalls
      (heapletProjection (written 0).blocks.layout before.tags before.target)
      (callProjection (written 0).blocks.layout before.calls) (written 0) (written 0) $$ []
  · iapply PublicHeap.of_private (GF := GF) (tags := names.borrow.tags) (publicCalls := names.publicCalls)
      (fun _ => rfl) (fun loc present => (written_heap_only 0 present).symm ▸ privateByte)
  ihave combined : Composite.WithPublicHeap names (entryTable 0) (entryTable 10) Eq
      before (written 0) (written 0) $$ [world registry taint]
  · simp only [Composite.WithPublicHeap, Composite.Interp, before, maps, Composite.Maps.empty, TablesAt]
    iframe target source world registry taint privateHeap
  ihave #scalars : PublicScalar.Related names.borrow.tags names.publicCalls
      (.integer 0) (.integer 0) $$ []
  · simp only [PublicScalar.Related, PublicScalar.withCalls]
    exact pure_intro True.intro
  ihave #pointer : PublicScalar.Related names.borrow.tags names.publicCalls
      (.pointer address rootTag) (.pointer address rootTag) $$ []
  · simp only [PublicScalar.Related, PublicScalar.withCalls]
    iframe root
    exact pure_intro ⟨True.intro, True.intro⟩
  imod (Composite.publish_heap names (maps := maps) (loc := address) (tag := writerTag)
    (entries := protectedEntries) (vt := .integer 0) (vs := .integer 0) (fun _ => rfl)
    (PublicScalar.Related names.borrow.tags names.publicCalls
      (.pointer address rootTag) (.pointer address rootTag))) $$
      [$combined $call $writer $scalars $pointer] with ⟨combined, call, _, #returned⟩
  iunfold Composite.WithPublicHeap at combined
  icases combined with ⟨world, #heap⟩
  have noPrivate : ¬ (heapletProjection (written 0).blocks.layout publishedTags ∅).privateAt
      (callProjection (written 0).blocks.layout (callEntry protector ∅)) address :=
    CallResource.Simulation.Cleanup.no_private_empty
  isimp only [maps, Composite.Maps.empty] at heap
  have published := PublicHeap.at_public (GF := GF) (tags := names.borrow.tags)
    (publicCalls := names.publicCalls) (t := written 0) (s := written 0) (by rw [written_byte 0]; rfl) noPrivate
  simp only [publishedTags] at published
  ihave #byte := published $$ heap
  ihave ⟨world, %observed⟩ := Composite.observe_pointer names $$ [$world $returned]
  ihave ⟨%other, %loaded, _⟩ := PublicScalar.read_at (written_byte 0) $$ byte
  imodintro
  iexists names
  simp only [Composite.WithPublicHeap, publishedTags, Composite.Maps.empty]
  isimp only [maps, Composite.Maps.empty] at world
  iframe world heap call returned byte
  rw [denote_entry 0, denote_entry 10]
  have aligned := append sourcePaths.2 (Entry.Scheduled.prefix_run align_prefix)
  exact pure_intro ⟨targetPaths.1, sourcePaths.1, aligned, observed.2.2.1, other, loaded⟩

/-- Relate the public pointer actually returned by both installed writers,
then publish the aligned byte and recover its resource-valued observation. -/
theorem composite_publication [ProgramResource GF] [PublicCallResource GF] [Taint.Resource GF] :
    ⊢ |==> ∃ names : Composite.Names,
      Composite.Interp (GF := GF) names (entryTable 0) (entryTable 10) Eq
        { Composite.Maps.empty with calls := callEntry protector ∅, tags := publishedTags }
        (written 0) (written 0) ∗
      CallResource.Fragment names.borrow.calls protector ∅ ∗
      PublicScalar.Related names.borrow.tags names.publicCalls (.pointer address rootTag) (.pointer address rootTag) ∗
      PublicScalar.At names.borrow.tags names.publicCalls (written 0) (written 0) address ∗
      ⌜Concurrent.PoolSteps (Entry.Scheduled.Step (denote (entryTable 0))) start
          (List.replicate 13 0) (writerResult 0) ∧
        Concurrent.PoolSteps (Entry.Scheduled.Step (denote (entryTable 10))) start
          (List.replicate 13 0) (writerResult 10) ∧
        Concurrent.PoolSteps (Entry.Scheduled.Step (denote (entryTable 10))) start
          (List.replicate 16 0) (checkpoint 0) ∧
        rootTag < (written 0).nextTag ∧
        ∃ value : Sparse.Scalar, (written 0).heap address = some value ∧
          PublicScalar.Observation (.integer 0) value⌝ := by
  imod (composite_publication_heap (GF := GF)) with ⟨%names, world, call, #pointer, #byte, %run⟩
  iunfold Composite.WithPublicHeap at world
  icases world with ⟨world, _⟩
  imodintro
  iexists names
  iframe world call pointer byte %run

/-- Using the installed publication's pointer result, execute the literal
follow-on allocation and pointer store. Both public bytes are interpreted,
including the old writer byte outside the allocation footprint. -/
theorem publication_pointer_extension_world [ProgramResource GF] [PublicCallResource GF] [Taint.Resource GF] :
    ⊢ |==> ∃ names : Composite.Names,
      Composite.WithPublicHeap (GF := GF) names (entryTable 0) (entryTable 10) Eq
        { Composite.Maps.empty with
          calls := callEntry protector ∅
          tags := Iris.Std.insert publishedTags (written 0).nextTag .publicTag }
        pointerExtension pointerExtension ∗
      TagView.Fragment names.borrow.tags (written 0).nextTag .publicTag ∗
      CallResource.Fragment names.borrow.calls protector ∅ ∗
      PublicScalar.At names.borrow.tags names.publicCalls pointerExtension pointerExtension address ∗
      PublicScalar.At names.borrow.tags names.publicCalls pointerExtension pointerExtension (2, 0) ∗
      ⌜Source.Steps (Entry.Allocation.Head (denote (entryTable 0))) 3 pointerExtensionCode (written 0)
          (.val [.poison]) pointerExtension ∧
        Source.Steps (Entry.Allocation.Head (denote (entryTable 10))) 3 pointerExtensionCode (written 0)
          (.val [.poison]) pointerExtension ∧
        pointerExtension.heap address = some (.integer 0) ∧
        pointerExtension.heap (2, 0) = some (.pointer address rootTag)⌝ := by
  imod (composite_publication_heap (GF := GF)) with ⟨%names, world, call, #pointer, _, _⟩
  let maps : Composite.Maps :=
    { Composite.Maps.empty with calls := callEntry protector ∅, tags := publishedTags }
  have restore := Composite.alloc_public_initialized (GF := GF) names (maps := maps)
    (targetProgram := entryTable 0) (sourceProgram := entryTable 10) (s := written 0)
    (actual := pointer_extension_alloc (denote (entryTable 0)))
    (vt := .pointer address rootTag) (vs := .pointer address rootTag)
    (fun _ => (rfl : (.pointer address rootTag : Sparse.Scalar) = .pointer address rootTag))
    (CallResource.Fragment names.borrow.calls protector ∅)
  imod restore $$ [$world $pointer $call] with ⟨%steps, world, #root, call⟩
  iunfold Composite.WithPublicHeap at world
  icases world with ⟨world, #heap⟩
  have named : Entry.Allocation.withCell (written 0) 2 (.pointer address rootTag) = pointerExtension := rfl
  isimp only [maps, Composite.Maps.empty, named] at world heap
  have newByte : pointerExtension.heap (2, 0) = some (.pointer address rootTag) := rfl
  have oldByte : pointerExtension.heap address = some (.integer 0) := by
    rw [show pointerExtension.heap address = (written 0).heap address from rfl, written_byte]
  have publicAt {loc : Location} (present : (pointerExtension.heap loc).isSome = true) :=
    PublicHeap.at_public (GF := GF) (tags := names.borrow.tags) (publicCalls := names.publicCalls)
      (t := pointerExtension) (s := pointerExtension)
      (view := heapletProjection pointerExtension.blocks.layout
        (Iris.Std.insert publishedTags (written 0).nextTag .publicTag) ∅)
      (owners := callProjection pointerExtension.blocks.layout (callEntry protector ∅))
      present CallResource.Simulation.Cleanup.no_private_empty
  ihave #old := publicAt (loc := address) (by rw [oldByte]; rfl) $$ heap
  ihave #new := publicAt (loc := (2, 0)) (by rw [newByte]; rfl) $$ heap
  imodintro
  iexists names
  simp only [Composite.WithPublicHeap, Composite.Maps.empty]
  iframe world heap root call old new
  exact pure_intro ⟨pointer_extension_steps (pointer_extension_alloc _) steps.2.1,
    pointer_extension_steps steps.1 steps.2.2, oldByte, newByte⟩

/-- Using the installed publication's pointer result, execute the literal
follow-on allocation and pointer store. Both public bytes are interpreted,
including the old writer byte outside the allocation footprint. -/
theorem publication_pointer_extension [ProgramResource GF] [PublicCallResource GF] [Taint.Resource GF] :
    ⊢ |==> ∃ names : Composite.Names,
      PublicHeap.Related (GF := GF) names.borrow.tags names.publicCalls
        (CallResource.Simulation.heapletProjection pointerExtension.blocks.layout publishedTags ∅)
        (CallResource.Simulation.callProjection pointerExtension.blocks.layout (callEntry protector ∅))
        pointerExtension pointerExtension ∗
      PublicScalar.At names.borrow.tags names.publicCalls pointerExtension pointerExtension address ∗
      PublicScalar.At names.borrow.tags names.publicCalls pointerExtension pointerExtension (2, 0) ∗
      ⌜Source.Steps (Entry.Allocation.Head (denote (entryTable 0))) 3 pointerExtensionCode (written 0)
          (.val [.poison]) pointerExtension ∧
        Source.Steps (Entry.Allocation.Head (denote (entryTable 10))) 3 pointerExtensionCode (written 0)
          (.val [.poison]) pointerExtension ∧
        pointerExtension.heap address = some (.integer 0) ∧
        pointerExtension.heap (2, 0) = some (.pointer address rootTag)⌝ := by
  imod (publication_pointer_extension_world (GF := GF)) with ⟨%names, world, _, _, #old, #new, %run⟩
  iunfold Composite.WithPublicHeap at world
  icases world with ⟨_, #heap⟩
  isimp only [Composite.Maps.empty] at heap
  have noViews :
      heapletProjection pointerExtension.blocks.layout
        (Iris.Std.insert publishedTags (written 0).nextTag .publicTag) ∅ =
      heapletProjection pointerExtension.blocks.layout publishedTags ∅ := by
    simp [heapletProjection, TagView.viewByte, Iris.Std.get?_empty]
  isimp only [noViews] at heap
  imodintro
  iexists names
  iframe heap old new %run

end Iris

/-- The forced writer and cleanup paths cover every actual returning target schedule. -/
theorem match_return (GF : BundledGFunctors.{0, 0, 0}) [CallResource.Resource GF]
    [TagView.Resource GF] [HeapView.Resource GF] {schedule : List Nat} {last : Example18.Pool}
    {value : Source.Result}
    (run : Concurrent.PoolSteps (Entry.Scheduled.Step (program 0)) start schedule last)
    (returned : last.threads[0]? = some (.inr value)) :
    value = result ∧ last = stop ∧
      (∃ rest, schedule = List.replicate 14 0 ++ rest ∧
        Concurrent.PoolSteps (Entry.Scheduled.Step (program 0)) start (List.replicate 14 0) (checkpoint 0) ∧
        Concurrent.PoolSteps (Entry.Scheduled.Step (program 0)) (checkpoint 0) rest last) ∧
      Concurrent.PoolSteps (Entry.Scheduled.Step (program 10)) start (List.replicate 14 0) (checkpoint 10) ∧
      Replay (Entry.Scheduled.Step (program 10)) 0 (checkpoint 10) stop ∧
      Replay (Entry.Scheduled.Step (program 10)) 0 start stop ∧
      (checkpoint 0).state.heap address = some (.integer 0) ∧
      (checkpoint 10).state.heap address = some (.integer 10) ∧
      CallResource.ProtectedAt (checkpoint 0).state protector writerTag address ∧
      CallResource.ProtectedAt (checkpoint 10).state protector writerTag address ∧
      stop.state.heap = Sparse.empty.heap ∧ stop.state.blocks = Sparse.empty.blocks ∧
      protector ∉ stop.state.calls := by
  obtain ⟨rest, schedule, tail⟩ := Entry.Scheduled.prefix_return (writer_prefix 0) run returned
  obtain ⟨_, _, remaining⟩ := Entry.Scheduled.prefix_return (cleanup_prefix _ close_leaf free_head) tail returned
  obtain ⟨_, rfl⟩ := stop_fixed remaining
  have ret : value = result := Sum.inr.inj (Option.some.inj returned.symm)
  have sourceWriter := Entry.Scheduled.prefix_run (writer_prefix 10)
  have sourceTail := source_finish GF
  exact ⟨ret, rfl, ⟨rest, schedule, Entry.Scheduled.prefix_run (writer_prefix 0), tail⟩,
    sourceWriter, sourceTail, replay_trans ⟨14, sourceWriter⟩ sourceTail,
    written_byte 0, written_byte 10, checkpoint_protected 0, checkpoint_protected 10, final_empty⟩

theorem finite_return_refinement (GF : BundledGFunctors.{0, 0, 0})
    [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
    {schedule : List Nat} {last : Example18.Pool} {value : Source.Result}
    (run : Concurrent.PoolSteps (Entry.Scheduled.Step (program 0)) start schedule last)
    (returned : last.threads[0]? = some (.inr value)) :
    (∃ writerEnd writerValue,
      Replay (Activation.Step (Guarded.EmptyMain.program 10)) 0 Guarded.EmptyMain.ready writerEnd ∧
      writerEnd.threads[0]? = some (.inr writerValue) ∧
      publicObservation Guarded.EmptyMain.publicArg writerValue ∧
      CallResource.ProtectedAt (Guarded.EmptyMain.stop 0).state protector writerTag address ∧
      CallResource.ProtectedAt writerEnd.state protector writerTag address) ∧
    ∃ sourceEnd sourceValue,
      Replay (Entry.Scheduled.Step (program 10)) 0 start sourceEnd ∧
      sourceEnd.threads[0]? = some (.inr sourceValue) ∧
      publicObservation value sourceValue ∧
      Source.StateWF last.state ∧ Source.StateWF sourceEnd.state ∧
      Dead last.state sourceEnd.state protector ∧
      last.state.heap address = Sparse.empty.heap address ∧
      sourceEnd.state.heap address = Sparse.empty.heap address := by
  have writer := writer_return_adequacy GF
  obtain ⟨valueEq, lastEq, _, _, _, wholeReplay, _, _, _, _, _, _⟩ :=
    match_return GF run returned
  subst last
  subst value
  have targetEmpty : stop.state.heap address = Sparse.empty.heap address := by
    rw [show stop.state = freed from rfl, final_empty.1]
  have sourceEmpty : stop.state.heap address = Sparse.empty.heap address := targetEmpty
  have related : publicObservation result result := by
    exact ⟨Or.inl rfl, trivial⟩
  exact ⟨writer, ⟨stop, result, wholeReplay, rfl, related,
    freed_wf, freed_wf, stop_dead, targetEmpty, sourceEmpty⟩⟩

theorem finite_sample (GF : BundledGFunctors.{0, 0, 0})
    [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF] :
    ∃ sourceEnd sourceValue,
      Replay (Entry.Scheduled.Step (program 10)) 0 start sourceEnd ∧
      sourceEnd.threads[0]? = some (.inr sourceValue) ∧
      publicObservation result sourceValue ∧
      Source.StateWF stop.state ∧ Source.StateWF sourceEnd.state ∧
      Dead stop.state sourceEnd.state protector ∧
      stop.state.heap address = Sparse.empty.heap address ∧
      sourceEnd.state.heap address = Sparse.empty.heap address := by
  exact (finite_return_refinement GF sample_target (by rfl)).2

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain
