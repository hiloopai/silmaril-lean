module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Thms

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.Client

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program overwrite seq)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed
open Iris Iris.Algebra Iris.Std Iris.Std.PartialMap Iris.BI ProofMode

attribute [local instance] lexOrd

abbrev address : Location := (1, 0)

private def writer : Sparse.Item :=
  ⟨⟨1, [0], some ⟨0, .strong⟩, .reserved false⟩,
    fun off => if off = 0 then some ⟨.initialized, .reserved false⟩ else none⟩

private def aliasItem (tag : Sparse.NumericTag) : Sparse.Item :=
  ⟨⟨tag, [0], none, .frozen⟩, fun off => if off = 0 then some ⟨.initialized, .frozen⟩ else none⟩

private def tree : Sparse.Tree := [Entry.Allocation.root 0, writer, aliasItem 2, aliasItem 3]

def incoming : Sparse.State :=
  { Entry.Allocation.withCell Sparse.empty 1 (.integer 11) with
    blocks := replaceBlock Sparse.empty.blocks 1 tree
    nextTag := 4 }

private def place : Sparse.Place := ⟨address, 1, 1⟩

private def setZero (item : Sparse.Item) (permission : Permission) : Sparse.Item :=
  { item with entries := fun off =>
      if off = 0 then some ⟨.initialized, permission⟩ else item.entries off }

private def root' : Sparse.Item := setZero (Entry.Allocation.root 0) .active
private def writer' : Sparse.Item := setZero writer .active
private def firstAlias' : Sparse.Item := setZero (aliasItem 2) .disabled
private def secondAlias' : Sparse.Item := setZero (aliasItem 3) .disabled
private def activeTree : Sparse.Tree := [root', writer', firstAlias', secondAlias']

def activated : Sparse.State :=
  { overwrite incoming address (.integer 17) with blocks := replaceBlock incoming.blocks 1 activeTree }

def sourceActivated : Sparse.State :=
  { overwrite incoming address (.integer 19) with blocks := replaceBlock incoming.blocks 1 activeTree }

def final : Sparse.State := overwrite sourceActivated address (.integer 23)

private theorem writeItem_zero {calls : List CallId} {item : Sparse.Item} {perm : Permission}
    (step : ProtectedWrite.writeAt calls [0, 1] item 0 = some ⟨.initialized, perm⟩) :
    ProtectedWrite.writeItem calls [0, 1] [0] item = some (setZero item perm) := by
  simp [ProtectedWrite.writeItem, step, setZero]
  funext off
  by_cases eq : off = 0 <;> simp [eq, step]

private theorem setZero_repeat (item : Sparse.Item) (p : Permission) :
    setZero (setZero item p) p = setZero item p := by
  suffices (fun off : Int => if off = 0 then some ⟨.initialized, p⟩ else
    (setZero item p).entries off) = (setZero item p).entries by
    simpa only [setZero] using congrArg (fun entries => Sparse.Item.mk item.info entries) this
  funext off
  by_cases h : off = 0 <;> simp [setZero, h]

private theorem initial_write : ProtectedWrite.write tree incoming.calls place = some activeTree := by
  change List.mapM (ProtectedWrite.writeItem [0] [0, 1] [0]) tree = some activeTree
  have a : ProtectedWrite.writeAt [0] [0, 1] (Entry.Allocation.root 0) 0 =
      some ⟨.initialized, .active⟩ := rfl
  have b : ProtectedWrite.writeAt [0] [0, 1] writer 0 = some ⟨.initialized, .active⟩ := by
    unfold ProtectedWrite.writeAt
    apply (applyAccessPerm_eq_some_iff ..).mpr
    refine ⟨rfl, ⟨fun _ => .inl rfl, fun _ => rfl⟩, ?_⟩
    intro _ _ different
    cases different
  have c : ProtectedWrite.writeAt [0] [0, 1] (aliasItem 2) 0 =
      some ⟨.initialized, .disabled⟩ := rfl
  have d : ProtectedWrite.writeAt [0] [0, 1] (aliasItem 3) 0 =
      some ⟨.initialized, .disabled⟩ := rfl
  simp [tree, activeTree, root', writer', firstAlias', secondAlias', List.mapM_cons,
    writeItem_zero a, writeItem_zero b, writeItem_zero c, writeItem_zero d]

private theorem active_write : ProtectedWrite.write activeTree activated.calls place = some activeTree := by
  change List.mapM (ProtectedWrite.writeItem [0] [0, 1] [0]) activeTree = some activeTree
  have a : ProtectedWrite.writeAt [0] [0, 1] root' 0 = some ⟨.initialized, .active⟩ := rfl
  have b : ProtectedWrite.writeAt [0] [0, 1] writer' 0 = some ⟨.initialized, .active⟩ := by
    unfold ProtectedWrite.writeAt
    apply (applyAccessPerm_eq_some_iff ..).mpr
    refine ⟨rfl, ⟨fun _ => .inl rfl, fun _ => rfl⟩, ?_⟩
    intro _ _ different
    cases different
  have c : ProtectedWrite.writeAt [0] [0, 1] firstAlias' 0 = some ⟨.initialized, .disabled⟩ := rfl
  have d : ProtectedWrite.writeAt [0] [0, 1] secondAlias' 0 = some ⟨.initialized, .disabled⟩ := rfl
  have a' : ProtectedWrite.writeItem [0] [0, 1] [0] root' = some root' := by
    simpa only [root', setZero_repeat] using writeItem_zero a
  have b' : ProtectedWrite.writeItem [0] [0, 1] [0] writer' = some writer' := by
    simpa only [writer', setZero_repeat] using writeItem_zero b
  have c' : ProtectedWrite.writeItem [0] [0, 1] [0] firstAlias' = some firstAlias' := by
    simpa only [firstAlias', setZero_repeat] using writeItem_zero c
  have d' : ProtectedWrite.writeItem [0] [0, 1] [0] secondAlias' = some secondAlias' := by
    simpa only [secondAlias', setZero_repeat] using writeItem_zero d
  simp [activeTree, List.mapM_cons, a', b', c', d']

def program : Program := fun _ => none
def doneExpr : Source.Expr := .val [.integer 47]
def privateStore (v : Int) (tail : Source.Expr) : Source.Expr :=
  seq (.write (.place place) (.val [.integer v])) tail

/-- Check both actual steps of the selected thread. The activation advances to
the poison binding, followed by the ordinary binding and source-only store. -/
theorem physical_run :
    Activation.Step program incoming (privateStore 19 (privateStore 23 doneExpr))
      (.inl (seq (.val [.poison]) (privateStore 23 doneExpr))) sourceActivated ∧
    Activation.Step program sourceActivated (seq (.val [.poison]) (privateStore 23 doneExpr))
      (.inl (privateStore 23 doneExpr)) sourceActivated ∧
    Activation.Step program sourceActivated (privateStore 23 doneExpr)
      (.inl (seq (.val [.poison]) doneExpr)) final := by
  refine ⟨Activation.literal_store_step_iff.mpr ⟨rfl, rfl, tree, activeTree, rfl, initial_write, rfl⟩,
    ?_, Activation.literal_store_step_iff.mpr ⟨rfl, rfl, activeTree, activeTree, rfl, active_write, ?_⟩⟩
  · exact Or.inl ⟨privateStore 23 doneExpr,
      ⟨[], _, _, rfl, rfl, .pure (.letPS (r := .val [.poison]) rfl)⟩, rfl⟩
  · suffices replaceBlock sourceActivated.blocks 1 activeTree = sourceActivated.blocks by
      simp [final, this, overwrite]
    funext block
    by_cases atBlock : block = 1 <;> simp [sourceActivated, replaceBlock, atBlock]

theorem target_activates :
    Activation.Step program incoming (privateStore 17 doneExpr)
      (.inl (seq (.val [.poison]) doneExpr)) activated :=
  Activation.literal_store_step_iff.mpr ⟨rfl, rfl, tree, activeTree, rfl, initial_write, rfl⟩

private theorem reserved_owns : ReservedControl incoming address 1 (.integer 11) := by
  refine ⟨rfl, tree, writer, rfl, rfl, rfl, ?_⟩
  intro item mem
  simp only [tree, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, _root_.or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · rfl
  · rfl
  all_goals exact Or.inr (fun h => Permission.noConfusion h)

private theorem public_owns {tag : Sparse.NumericTag} (aliasTag : tag = 2 ∨ tag = 3) :
    PublicControl incoming address tag (.integer 11) := by
  intro t atTree item mem tagAt _
  have atBlock : incoming.blocks address.1 = some tree := rfl
  rw [atBlock] at atTree
  cases atTree
  simp only [tree, List.mem_cons, List.not_mem_nil, _root_.or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · change 0 = tag at tagAt
    rcases aliasTag with rfl | rfl <;> cases tagAt
  · change 1 = tag at tagAt
    rcases aliasTag with rfl | rfl <;> cases tagAt
  all_goals
    refine ⟨⟨rfl, ?_⟩, rfl⟩
    intro other otherMem
    simp only [tree, List.mem_cons, List.not_mem_nil, _root_.or_false] at otherMem
    rcases otherMem with rfl | rfl | rfl | rfl <;>
      first
      | exact True.intro
      | exact (show Permission.active ≠ .disabled from fun h => Permission.noConfusion h)
      | exact (show Permission.reserved false ≠ .active from fun h => Permission.noConfusion h)
      | exact (show Permission.frozen ≠ .active from fun h => Permission.noConfusion h)

abbrev firstTag : Table := Iris.Std.insert ∅ 1 .reserved
abbrev secondTag : Table := Iris.Std.insert firstTag 2 .publicTag
abbrev initialTags : Table := Iris.Std.insert secondTag 3 .publicTag
abbrev tags : Table := activateKind initialTags 1

abbrev selected : HeapView.Contents := byteAt 0 (.integer 17)
abbrev aliases : HeapView.Contents := byteAt 0 (.integer 11)

abbrev firstView : HeapView.Map := Iris.Std.insert ∅ (1, 1) aliases
abbrev secondView : HeapView.Map := Iris.Std.insert firstView (2, 1) aliases
abbrev initialViews : HeapView.Map := Iris.Std.insert secondView (3, 1) aliases
abbrev views : HeapView.Map := writeByte initialViews 1 address (.integer 17)
abbrev sourceViews : HeapView.Map := writeByte initialViews 1 address (.integer 19)

private theorem key_data {tag : Sparse.NumericTag} {block : Block} {bytes : HeapView.Contents}
    (atKey : get? initialViews (tag, block) = some bytes) :
    block = 1 ∧ (tag = 1 ∨ tag = 2 ∨ tag = 3) ∧ bytes = aliases := by
  simp [initialViews, secondView, firstView, LawfulPartialMap.get?_insert_some_iff, get?_empty] at atKey
  rcases atKey with ⟨⟨t, b⟩, h⟩ | ⟨_, ⟨⟨t, b⟩, h⟩ | ⟨_, ⟨t, b⟩, h⟩⟩
  · exact ⟨b.symm, .inr (.inr t.symm), h.symm⟩
  · exact ⟨b.symm, .inr (.inl t.symm), h.symm⟩
  · exact ⟨b.symm, .inl t.symm, h.symm⟩

private theorem byte_data {off : Int} {value : Sparse.Scalar}
    (seen : get? aliases off = some value) : off = 0 ∧ value = .integer 11 := by
  by_cases same : off = 0
  · subst off
    exact ⟨rfl, (Option.some.inj ((get?_insert_eq rfl).symm.trans seen)).symm⟩
  · simp [aliases, byteAt, get?_insert_ne (Ne.symm same), get?_empty] at seen

private theorem projected : Projects initialTags initialViews incoming := by
  constructor
  · intro tag block bytes seen
    obtain ⟨_, rfl | rfl | rfl, _⟩ := key_data seen
    · exact ⟨.reserved, rfl, by simp⟩
    · exact ⟨.publicTag, rfl, by simp⟩
    · exact ⟨.publicTag, rfl, by simp⟩
  · intro _ _ _ _ _ one two
    exact (key_data one).1.trans (key_data two).1.symm
  · intro tag loc value kind atKind seen
    rcases loc with ⟨b, off⟩
    cases atKey : get? initialViews (tag, b) with
    | none => simp [viewByte, atKey] at seen
    | some bytes =>
      have entry : get? bytes off = some value := by simpa [viewByte, atKey] using seen
      obtain ⟨rfl, distinct, rfl⟩ := key_data atKey
      obtain ⟨rfl, rfl⟩ := byte_data entry
      rcases distinct with rfl | aliases
      · cases Option.some.inj (atKind.symm.trans (show get? initialTags 1 = some .reserved from rfl))
        exact reserved_owns
      · have pub : get? initialTags tag = some .publicTag := by rcases aliases with rfl | rfl <;> rfl
        cases Option.some.inj (atKind.symm.trans pub)
        exact public_owns aliases

private theorem interpreted : Interpretation initialTags initialViews initialViews incoming incoming := by
  refine ⟨?_, projected, projected, fun _ _ => rfl⟩
  intro tag kind found
  have bound : tag < incoming.nextTag := by
    simp [initialTags, secondTag, firstTag, LawfulPartialMap.get?_insert_some_iff, get?_empty] at found
    rcases found with ⟨rfl, _⟩ | ⟨_, ⟨rfl, _⟩ | ⟨_, rfl, _⟩⟩ <;> decide
  exact ⟨bound, bound⟩

private theorem separated : PrivateSeparated initialTags initialViews 1 address.1 := by
  intro tag bytes different found
  obtain ⟨_, same | aliasTag, _⟩ := key_data found
  · exact (different same).elim
  · rcases aliasTag with rfl | rfl <;> rfl

variable {GF : BundledGFunctors} [TagView.Resource GF] [HeapView.Resource GF]
local bi (IProp GF)

omit [HeapView.Resource GF] in
private theorem allocate_tags :
    ⊢ |==> ∃ name, Authority (GF := GF) name initialTags ∗ Fragment name 1 .reserved ∗
      Fragment name 2 .publicTag ∗ Fragment name 3 .publicTag := by
  have empty : ⊢ |==> ∃ name, Authority (GF := GF) name (∅ : Table) := ghost_map_alloc_empty
  imod empty with ⟨%name, auth⟩
  imod TagView.insert (tag := 1) (next := .reserved) (kinds := ∅) rfl iprop(emp)
    $$ [$auth] with ⟨auth, reserved, _⟩
  imod TagView.insert (tag := 2) (next := .publicTag) (kinds := firstTag) rfl iprop(emp)
    $$ [$auth] with ⟨auth, first, _⟩
  imod TagView.insert (tag := 3) (next := .publicTag) (kinds := secondTag) rfl iprop(emp)
    $$ [$auth] with ⟨auth, second, _⟩
  imodintro
  iexists name
  iframe auth reserved first second

omit [TagView.Resource GF] in
private theorem allocate_views :
    ⊢ |==> ∃ name, ghost_map_auth (GF := GF) name (.own 1) initialViews ∗
      ghost_map_elem name (.own 1) (1, 1) aliases ∗ ghost_map_elem name .discard (2, 1) aliases ∗
      ghost_map_elem name .discard (3, 1) aliases := by
  imod (ghost_map_alloc_empty (H := HeapView.ViewMap) (V := HeapView.Contents)) with ⟨%name, auth⟩
  imod ghost_map_insert (m := (∅ : HeapView.Map)) (1, 1) aliases rfl $$ auth with ⟨auth, full⟩
  imod ghost_map_insert_persist (m := firstView) (2, 1) aliases rfl $$ auth with ⟨auth, first⟩
  imod ghost_map_insert_persist (m := secondView) (3, 1) aliases rfl $$ auth with ⟨auth, second⟩
  imodintro
  iexists name
  iframe auth full first second

/-- Allocate the mixed authorities before the paired activation. The upgraded
source fragment goes directly into the later source-only store. -/
theorem allocated_run :
    ⊢ |==> ∃ tn gt gs,
      ⌜PublicAliasesDisabled initialTags initialViews address activated ∧
        PublicAliasesDisabled initialTags initialViews address sourceActivated ∧
        activated.heap address = some (.integer 17) ∧ sourceActivated.heap address = some (.integer 19) ∧
        final.heap address = some (.integer 23) ∧
        (final.blocks 1).map (fun items => items.map (·.effective 0)) =
          some [⟨.initialized, .active⟩, ⟨.initialized, .active⟩,
            ⟨.initialized, .disabled⟩, ⟨.initialized, .disabled⟩]⌝ ∗
      Views (GF := GF) tn gt gs tags views (writeByte sourceViews 1 address (.integer 23)) activated final ∗
      Fragment tn 1 .active ∗ Fragment tn 2 .publicTag ∗ Fragment tn 3 .publicTag ∗
      ghost_map_elem gt (.own 1) (1, 1) selected ∗
      ghost_map_elem gs (.own 1) (1, 1) (byteAt 0 (.integer 23)) ∗
      ghost_map_elem gt .discard (2, 1) aliases ∗ ghost_map_elem gt .discard (3, 1) aliases ∗
      ghost_map_elem gs .discard (2, 1) aliases ∗ ghost_map_elem gs .discard (3, 1) aliases := by
  imod allocate_tags with ⟨%tn, tags, writer, tagTwo, tagThree⟩
  imod allocate_views with ⟨%gt, target, targetFull, targetTwo, targetThree⟩
  imod allocate_views with ⟨%gs, source, sourceFull, aliasTwo, aliasThree⟩
  have valid := interpreted
  ihave world : Views tn gt gs initialTags initialViews initialViews incoming incoming $$ [tags target source]
  · iunfold Views
    iframe tags target source %valid
  imod activate (loc := address) separated separated target_activates physical_run.1
    iprop(Fragment tn 2 .publicTag ∗ Fragment tn 3 .publicTag ∗
      ghost_map_elem gt .discard (2, 1) aliases ∗ ghost_map_elem gt .discard (3, 1) aliases ∗
      ghost_map_elem gs .discard (2, 1) aliases ∗ ghost_map_elem gs .discard (3, 1) aliases)
    $$ [$world $writer $targetFull $sourceFull $tagTwo $tagThree $targetTwo $targetThree $aliasTwo $aliasThree]
    with ⟨%disabled, world, writer, targetFull, sourceFull, tagTwo, tagThree,
      targetTwo, targetThree, aliasTwo, aliasThree⟩
  have apart : PrivateSeparated tags sourceViews 1 address.1 :=
    activation_separated (loc := address) (sourceValue := 19) separated
  imod store (loc := address) apart (Or.inr rfl) physical_run.2.2
    iprop(Fragment tn 2 .publicTag ∗ Fragment tn 3 .publicTag ∗
      ghost_map_elem gt (.own 1) (1, 1) selected ∗
      ghost_map_elem gt .discard (2, 1) aliases ∗ ghost_map_elem gt .discard (3, 1) aliases ∗
      ghost_map_elem gs .discard (2, 1) aliases ∗
      ghost_map_elem gs .discard (3, 1) aliases)
    $$ [$world $writer $sourceFull $tagTwo $tagThree $targetFull $targetTwo $targetThree $aliasTwo $aliasThree]
    with ⟨world, writer, sourceFull, tagTwo, tagThree, targetFull, targetTwo, targetThree, aliasTwo, aliasThree⟩
  imodintro
  iexists tn, gt, gs
  iframe world writer sourceFull tagTwo tagThree targetFull targetTwo targetThree aliasTwo aliasThree
  ipureintro
  exact ⟨disabled.1, disabled.2, rfl, rfl, rfl, rfl⟩

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint
  renaming Resource → TaintResource, Interp → TaintInterp, Token → TaintToken
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint
  renaming init → initTaint, store → preserveTaint, register_store → registerTaint, sound → taintSound

omit [TagView.Resource GF] [HeapView.Resource GF] in
private theorem register_alias [TaintResource GF] {tail : Source.Expr}
    (actual : Activation.Step program incoming (privateStore 19 tail)
      (.inl (seq (.val [.poison]) tail)) sourceActivated) (frame : IProp GF) :
    ⊢ frame ==∗ ∃ name : GName,
      TaintInterp name sourceActivated ∗ TaintToken name 2 address ∗ frame := by
  iintro frame
  imod (initTaint (GF := GF) incoming) with ⟨%name, emptyRegistry⟩
  ihave registry : TaintInterp name incoming $$ [emptyRegistry]
  · iunfold TaintInterp
    iexists (∅ : Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.Table)
    iexact emptyRegistry
  imod (registerTaint (tag := 2) (tree := tree) (writer := writer) (alias := aliasItem 2)
    actual rfl rfl rfl rfl (by intro h; cases h) (by decide) frame) $$
      [$registry $frame] with ⟨registry, #token, frame⟩
  imodintro
  iexists name
  iframe registry token frame

omit [TagView.Resource GF] [HeapView.Resource GF] in
/-- Check a readable public Frozen alias, its physical invalidation by the
protected activation, and its failed copies before and after a second store. -/
theorem tainted_alias [TaintResource GF] (frame : IProp GF) :
    ⊢ frame ==∗ ∃ name : GName, TaintInterp name final ∗ TaintToken name 2 address ∗ frame ∗
      ⌜(incoming.copy ⟨address, 2, 1⟩).isSome = true ∧
        sourceActivated.copy ⟨address, 2, 1⟩ = none ∧
        final.heap address = some (.integer 23) ∧ final.copy ⟨address, 2, 1⟩ = none⌝ := by
  iintro frame
  imod (register_alias physical_run.1 frame) $$ frame with ⟨%name, registry, #token, frame⟩
  ihave ⟨%firstFails, registry, _⟩ := taintSound $$ [$registry $token]
  ihave registry := preserveTaint physical_run.2.2 $$ registry
  ihave ⟨%lastFails, registry, _⟩ := taintSound $$ [$registry $token]
  imodintro
  iexists name
  iframe registry token frame
  refine pure_intro ⟨?_, firstFails, rfl, lastFails⟩
  simp [Sparse.State.copy, Sparse.Place.locations, Sparse.Place.offsets, Sparse.Blocks.read,
    Sparse.Item.read, Sparse.Item.readAt, Sparse.tagPath, incoming, tree, writer, aliasItem,
    Entry.Allocation.withCell, Entry.Allocation.root, replaceBlock, Sparse.empty, Sparse.Item.effective,
    Sparse.ItemInfo.path, applyAccessPerm, applyAccessPermInner, afterAccessInit, accessRelation,
    Relation.isLocal, protectorActive, List.mapM_cons]

private def retagExpr : Source.Expr :=
  .retag (.val [.pointer address 1]) (.val [.callId 0]) .mutable false 1 .fnEntry

def allocationThenRetag : Source.Expr := seq (.alloc 1) retagExpr

def allocated : Sparse.State :=
  Entry.Allocation.withCell sourceActivated 2 .poison

private theorem alloc_step :
    Entry.Allocation.Head program (.alloc 1) sourceActivated
      (.place (Entry.Allocation.cell sourceActivated 2)) allocated [] := by
  refine .alloc ⟨?_, .inr ⟨address, rfl, rfl⟩⟩ rfl
  intro p present
  by_cases same : p = address
  · subst p
    exact Nat.lt_succ_self 1
  · simp [sourceActivated, incoming, overwrite, same, Entry.Allocation.withCell, Sparse.empty] at present

private theorem retag_success : ∃ next, Entry.retag allocated address 1 0 = some next := by
  simp [Entry.retag, Entry.insertChild, Entry.beforeChildren, Entry.newChild, allocated, sourceActivated,
    incoming, Entry.Allocation.withCell, replaceBlock, activeTree, root', writer', firstAlias',
    secondAlias', setZero, Entry.Allocation.root, writer, aliasItem, Sparse.ItemInfo.path,
    Sparse.Blocks.read, Sparse.tagPath, Sparse.Place.offsets, Sparse.Item.read, Sparse.Item.readAt,
    Sparse.Item.effective, List.mapM_cons, applyAccessPerm, applyAccessPermInner, afterAccessInit,
    accessRelation, Relation.isLocal, protectorActive, retagProtector, Sparse.empty, overwrite, Function.comp_def, bind, Pure.pure]

private theorem alloc_retag_store :
    Activation.Step program incoming (privateStore 19 allocationThenRetag)
      (.inl (seq (.val [.poison]) allocationThenRetag)) sourceActivated :=
  Activation.literal_store_step_iff.mpr ⟨rfl, rfl, tree, activeTree, rfl, initial_write, rfl⟩

private theorem physical_alloc_retag {next : Sparse.State}
    (retag : Entry.retag allocated address 1 0 = some next) :
    Source.Steps (Entry.Allocation.Head program) 5
      (privateStore 19 allocationThenRetag) incoming
      (.val [.pointer address allocated.nextTag]) next := by
  refine ⟨_, sourceActivated, ⟨[.letRhs none allocationThenRetag], _, _, rfl, rfl,
    .entry (.openCall (.write rfl rfl rfl initial_write))⟩, ?_⟩
  refine ⟨allocationThenRetag, sourceActivated,
    ⟨[], _, _, rfl, rfl, .entry (.copyBind (.bind rfl))⟩, ?_⟩
  refine ⟨_, allocated, ⟨[.letRhs none retagExpr], _, _, rfl, rfl, alloc_step⟩, ?_⟩
  refine ⟨retagExpr, allocated, ⟨[], _, _, rfl, rfl, .entry (.copyBind (.bind rfl))⟩, ?_⟩
  exact ⟨_, next, ⟨[], _, _, rfl, rfl, .entry (.retagIS retag)⟩, rfl, rfl⟩

omit [TagView.Resource GF] [HeapView.Resource GF] in
/-- A physical write registers alias taint. The same persistent token
survives fresh allocation and a real retag on the alias's allocation. -/
theorem taint_after_alloc_retag [TaintResource GF] (frame : IProp GF) :
    ⊢ frame ==∗ ∃ name : GName, ∃ next : Sparse.State,
      TaintInterp name next ∗ TaintToken name 2 address ∗ frame ∗
      ⌜Source.Steps (Entry.Allocation.Head program) 5
        (privateStore 19 allocationThenRetag) incoming
        (.val [.pointer address allocated.nextTag]) next ∧
        next.copy ⟨address, 2, 1⟩ = none⌝ := by
  obtain ⟨next, retag⟩ := retag_success
  iintro frame
  imod (register_alias alloc_retag_store frame) $$ frame with ⟨%name, registry, #token, frame⟩
  ihave registry := Taint.transport (.alloc alloc_step) $$ registry
  ihave registry := Taint.transport (.retag retag) $$ registry
  ihave ⟨%fails, registry, _⟩ := taintSound $$ [$registry $token]
  imodintro
  iexists name, next
  iframe registry token frame
  exact pure_intro ⟨physical_alloc_retag retag, fails⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.Client
