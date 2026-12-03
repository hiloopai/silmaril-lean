module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Prefix.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.Thms

import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Overwrite.Thms

import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Thms

import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sparse.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Thms

import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall (seq callExpr)
open Example18.OpenCall.Context (plug_trace trace_append)
open Example18.PhaseScheduler (runtimePool)
open Source (PrimStep Steps Result)
open ProtectorEnd
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain
  (address rootTag writerTag protector oldTree writtenTree written publicArg mainBody start write_run
    protectedState opened allocated body_trace effect_trace atF callee prologue_wf)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded (Replay)

private abbrev root : Sparse.Item := Entry.Allocation.root rootTag
private abbrev child : Sparse.Item := Entry.reservedChild [rootTag] writerTag protector address.2
private def activeChild : Sparse.Item := Activation.activateItem writerTag address.2 child
private abbrev path : Tag := [rootTag, writerTag]
private abbrev activeTree : Sparse.Tree := [root, activeChild]

private theorem root_write (calls : List CallId) :
    ProtectedWrite.writeItem calls path [0] root = some root := by
  have atByte : ProtectedWrite.writeAt calls path root 0 = some ⟨.initialized, .active⟩ := rfl
  simp [ProtectedWrite.writeItem, atByte]
  congr
  funext off
  by_cases here : off = 0
  · subst off
    exact atByte
  · simp [Entry.Allocation.root, here]

private theorem child_write (calls : List CallId) :
    ProtectedWrite.writeItem calls path [0] child = some activeChild := by
  have atByte : ProtectedWrite.writeAt calls path child 0 = some ⟨.initialized, .active⟩ := by
    simp [ProtectedWrite.writeAt, Entry.reservedChild, Entry.newChild, Sparse.Item.effective,
      Sparse.ItemInfo.path, applyAccessPerm, accessRelation, Relation.isLocal, applyAccessPermInner, afterAccessInit]
  simp [ProtectedWrite.writeItem, atByte]
  congr
  funext off
  by_cases here : off = 0
  · subst off
    exact atByte
  · simp [here]

private theorem established_tree : writtenTree = activeTree := by
  have computed : ProtectedWrite.write oldTree (written 0).calls ⟨address, writerTag, 1⟩ = some activeTree := by
    have found : (oldTree.find? fun item => item.info.tag == writerTag) = some child := rfl
    simp only [ProtectedWrite.write, Nat.one_ne_zero, ite_false, found]
    change (do
      let a ← ProtectedWrite.writeItem (written 0).calls path [0] root
      let b ← ProtectedWrite.writeItem (written 0).calls path [0] child
      some [a, b]) = some activeTree
    rw [root_write, child_write]
    rfl
  exact Option.some.inj (write_run.symm.trans computed)

private theorem rewrite_child (calls : List CallId) :
    ProtectedWrite.writeItem calls path [0] activeChild = some activeChild := by
  have atByte : ProtectedWrite.writeAt calls path activeChild 0 = some ⟨.initialized, .active⟩ := by
    simp [ProtectedWrite.writeAt, activeChild, Activation.activateItem, Entry.reservedChild,
      Entry.newChild, Sparse.ItemInfo.path, Sparse.Item.effective, accessRelation, Relation.isLocal,
      applyAccessPerm, applyAccessPermInner, afterAccessInit]
  unfold ProtectedWrite.writeItem
  simp only [List.all_cons, atByte, Option.isSome_some, List.all_nil, Bool.and_self, ite_true,
    List.mem_singleton]
  apply congrArg some
  have entries : (fun off => if off = 0 then ProtectedWrite.writeAt calls path activeChild off
      else activeChild.entries off) = activeChild.entries := by
    funext off
    by_cases here : off = 0
    · subst off
      simp [activeChild, Activation.activateItem]
      exact atByte
    · simp [here]
  rw [entries]

private theorem active_write (live : List CallId) :
    ProtectedWrite.write activeTree live ⟨address, writerTag, 1⟩ = some activeTree := by
  have found : (activeTree.find? fun item => item.info.tag == writerTag) = some activeChild := rfl
  simp [ProtectedWrite.write, found, Sparse.Place.offsets, show activeChild.info.path = path from rfl,
    List.mapM_cons, root_write, rewrite_child]

private theorem written_blocks (value : Int) (b : Block) :
    (written value).blocks b = if b = address.1 then some activeTree else none := by
  by_cases here : b = address.1 <;> simp [written, established_tree, replaceBlock, here,
    protectedState, Entry.retagRoot, opened, Entry.initCall,
    allocated, Entry.Allocation.withCell, Sparse.empty]

theorem written_byte (value : Int) :
    (written value).heap address = some (.integer value) := by
  simp [written, OpenCall.overwrite]

/-- All physical WF clauses at the actual activation of the isolated protected writer.
The store keeps the layout and both nodes are initialized Active at the edited byte. -/
theorem written_wf (value : Int) : Source.StateWF (written value) := by
  have before := prologue_wf
  have actual : Activation.Step (fun _ => none) protectedState
      (seq (.write (.place ⟨address, writerTag, 1⟩) (.val [.integer value])) (.val []))
      (.inl (seq (.val [.poison]) (.val []))) (written value) :=
    Activation.literal_store_step_iff.mpr ⟨rfl, rfl, oldTree, writtenTree, rfl, write_run, rfl⟩
  have layout := CallResource.Simulation.literal_write_layout actual
  have kept := OpenCall.overwrite_wf (loc := address) (value := .integer value) before
    (show protectedState.heap address = some .poison from rfl)
  have same {b : Block} {tree : Sparse.Tree} (found : (written value).blocks b = some tree) :
      b = address.1 ∧ tree = activeTree := by
    rw [written_blocks] at found
    split at found
    · exact ⟨by assumption, (Option.some.inj found).symm⟩
    · contradiction
  have childEntry (off : Int) :
      activeChild.entries off = if off = 0 then some ⟨.initialized, .active⟩ else none := by
    by_cases here : off = 0 <;>
      simp [activeChild, Activation.activateItem, Entry.reservedChild, Entry.newChild, here]
  have init (off : Int) (item : Sparse.Item) (mem : item ∈ activeTree) :
      (item.effective off).init = .initialized ↔ off = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> by_cases here : off = 0 <;>
      simp [Sparse.Item.effective, Entry.Allocation.root, childEntry, here]
  have active (off : Int) (item : Sparse.Item) (mem : item ∈ activeTree) :
      (item.effective off).permission = .active ↔ off = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> by_cases here : off = 0 <;>
      simp [Sparse.Item.effective, Entry.Allocation.root, activeChild, Activation.activateItem,
        Entry.reservedChild, Entry.newChild, here]
  refine {
    metadata := ?_
    items := ?_
    roots := ?_
    moreInit := ?_
    moreActive := ?_
    protectedParents := ?_
    noActiveCousins := ?_ }
  · rw [layout]
    exact kept.metadata
  · intro b tree found item mem
    obtain ⟨rfl, rfl⟩ := same found
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact before.items address.1 oldTree rfl root (by simp [oldTree])
    · refine ⟨⟨[0], ?_⟩, ?_, ?_, ?_, ?_⟩
      · intro off defined
        by_cases here : off = 0
        · simp [here]
        · exact (defined (by simp [childEntry, here])).elim
      · intro impossible
        cases impossible
      · intro off _
        by_cases here : off = 0 <;>
          simp [Sparse.Item.effective, here, activeChild, Activation.activateItem, Entry.reservedChild, Entry.newChild]
      · intro off perm found
        by_cases here : off = 0 <;> simp [childEntry, here] at found
        cases found
        simp [LazyPermission.WellFormed]
      · intro off perm found _
        by_cases here : off = 0 <;> simp [childEntry, here] at found
        cases found
        exact True.intro
  · intro b tree found item mem isRoot
    obtain ⟨rfl, rfl⟩ := same found
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact kept.roots address.1 oldTree rfl root (by simp [oldTree]) isRoot
    · cases isRoot
  · intro b tree found parent mp child mc _ off ready
    obtain ⟨_, rfl⟩ := same found
    exact (init off parent mp).mpr ((init off child mc).mp ready)
  · intro b tree found parent mp child mc _ off ready
    obtain ⟨_, rfl⟩ := same found
    exact (active off parent mp).mpr ((active off child mc).mp ready)
  · intro b tree found parent mp child mc _ off ready _
    obtain ⟨_, rfl⟩ := same found
    rw [(active off parent mp).mpr ((init off child mc).mp ready)]
    intro impossible
    cases impossible
  · intro b tree found parent mp child mc cousin
    obtain ⟨_, rfl⟩ := same found
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mp mc
    rcases mp with rfl | rfl <;> rcases mc with rfl | rfl <;> cases cousin

/-- Read the written scalar through the still-live writer. Both tags are on
the local access path so the actual read is entry-preserving. -/
theorem written_copy (value : Int) :
    (written value).copy ⟨address, writerTag, 1⟩ = some ([.integer value], written value) := by
  have found : (written value).blocks address.1 = some activeTree := by rw [written_blocks]; rfl
  have unchanged : (written value).blocks.read (written value).calls ⟨address, writerTag, 1⟩ =
      some (written value).blocks := by
    apply CallResource.Simulation.Composite.Copy.read_blocks found (by rfl)
    intro item mem off inside
    have atZero : off = 0 := by
      simpa [Sparse.Place.offsets] using inside
    subst off
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨⟨.initialized, .active⟩, rfl, rfl⟩
    · refine ⟨⟨.initialized, .active⟩, rfl, ?_⟩
      change applyAccessPerm .read .self (protectorActive (written value).calls activeChild.info.protector)
        ⟨.initialized, .active⟩ = _
      simp [applyAccessPerm, applyAccessPermInner, Relation.isLocal, afterAccessInit]
  apply (Sparse.State.copy_positive_iff _ _ _ _ (by decide)).mpr
  exact ⟨rfl, _, unchanged, rfl⟩

/-- The fixed installed writer has allocated exactly its writer address. -/
theorem written_heap_only (value : Int) {loc : Location}
    (present : ((written value).heap loc).isSome = true) : loc = address := by
  by_cases same : loc = address
  · exact same
  · simp [written, OpenCall.overwrite, protectedState, Entry.retagRoot, opened,
      Entry.initCall, allocated, Entry.Allocation.withCell, Sparse.empty, same] at present

theorem pointer_extension_alloc (table : OpenCall.Program) :
    Entry.Allocation.Head table (.alloc 1) (written 0)
      (.place (Entry.Allocation.cell (written 0) 2))
      (Entry.Allocation.withCell (written 0) 2 .poison) [] := by
  have fresh : Entry.Allocation.FreshBlock (written 0).heap 2 := by
    refine ⟨?_, .inr ⟨address, by rw [written_byte 0]; rfl, rfl⟩⟩
    intro loc present
    rw [written_heap_only 0 present]
    decide
  have missing : (written 0).blocks 2 = none := by rw [written_blocks]; rfl
  exact .alloc fresh missing

theorem pointer_extension_steps {table : OpenCall.Program}
    (allocate : Entry.Allocation.Head table (.alloc 1) (written 0)
      (.place (Entry.Allocation.cell (written 0) 2)) (Entry.Allocation.withCell (written 0) 2 .poison) [])
    (initialWrite : Entry.Allocation.Head table
      (.write (.place (Entry.Allocation.cell (written 0) 2)) publicArg.toExpr)
      (Entry.Allocation.withCell (written 0) 2 .poison) (.val [.poison]) pointerExtension []) :
    Source.Steps (Entry.Allocation.Head table) 3 pointerExtensionCode (written 0)
      (.val [.poison]) pointerExtension := by
  let p := Entry.Allocation.cell (written 0) 2
  let value := Sparse.Scalar.pointer address rootTag
  let body : Source.Expr := .write (.var "x") (.val [value])
  let allocated := Entry.Allocation.withCell (written 0) 2 .poison
  refine ⟨.letE (some "x") (.place p) body, allocated,
    ⟨[.letRhs (some "x") body], _, _, rfl, rfl, allocate⟩, ?_⟩
  have substituted : body.bindResult (some "x") (.place p) = .write (.place p) (.val [value]) := by
    simp [body, Expr.bindResult, Expr.subst, Result.toExpr]
  refine ⟨.write (.place p) (.val [value]), allocated,
    ⟨[], _, _, rfl, substituted.symm, .entry (.copyBind (.bind rfl))⟩, ?_⟩
  exact ⟨_, pointerExtension, ⟨[], _, _, rfl, rfl, initialWrite⟩, rfl, rfl⟩

theorem checkpoint_protected (value : Int) :
    CallResource.ProtectedAt (checkpoint value).state protector writerTag address := by
  refine ⟨List.mem_cons_self, by change 1 < 2; decide, activeTree, activeChild, ?_, rfl, rfl, ?_⟩
  · change (written value).blocks address.1 = some activeTree
    rw [written_blocks, ite_eq_left rfl]
  · intro _ denied
    cases denied

private theorem aligned_state :
    {OpenCall.overwrite (written 10) address (.integer 0) with
      blocks := replaceBlock (written 10).blocks address.1 activeTree } = written 0 := by
  have heaps : (OpenCall.overwrite (written 10) address (.integer 0)).heap = (written 0).heap := by
    funext loc
    by_cases here : loc = address <;> simp [written, OpenCall.overwrite, here]
  have blocks : replaceBlock (written 10).blocks address.1 activeTree = (written 0).blocks := by
    funext b
    by_cases here : b = address.1 <;> simp [replaceBlock, written_blocks, here]
  have hc : (written 10).calls = (written 0).calls := rfl
  have ht : (written 10).nextTag = (written 0).nextTag := rfl
  have hn : (written 10).nextCall = (written 0).nextCall := rfl
  change Sparse.State.mk _ _ (written 10).calls (written 10).nextTag (written 10).nextCall = written 0
  rw [heaps, blocks, hc, ht, hn]

private theorem align_head (table : OpenCall.Program) :
    OpenCall.Head table (.write (.place ⟨address, writerTag, 1⟩) (.val [.integer 0]))
      (written 10) (.val [.poison]) (written 0) [] := by
  rw [← aligned_state]
  exact .write rfl (written_byte 10) (by rw [written_blocks, ite_eq_left rfl])
    (active_write (written 10).calls)

theorem align_leaf :
    Activation.Step (program 10) (written 10) alignCode (.inl (seq (.val [.poison]) closeCode)) (written 0) :=
  .inl ⟨_, ⟨[.letRhs none closeCode], _, _, rfl, rfl, align_head (program 10)⟩, rfl⟩

private theorem lift_open {table : OpenCall.Program} {n : Nat} {a b : Source.Expr} {s t : Sparse.State}
    (r : Steps (OpenCall.Head table) n a s b t) : Steps (Entry.Allocation.Head table) n a s b t := by
  induction n generalizing a s with
  | zero => exact r
  | succ n ih =>
    obtain ⟨next, mem, ⟨frames, redex, out, inp, result, h⟩, rest⟩ := r
    exact ⟨next, mem, ⟨frames, redex, out, inp, result, .entry (.openCall h)⟩, ih rest⟩

private theorem writer_result_steps (value : Int) {table : OpenCall.Program}
    (entryLookup : table "main" = some (main value))
    (writerLookup : table "f" = some (callee value)) :
    Source.Steps (Entry.Allocation.Head table) 13 (callExpr "main" (.val [.poison])) Sparse.empty
      (seq publicArg.toExpr (cleanup value)) (written value) := by
  let k := Source.Frame.letRhs none (cleanup value)
  have prologue := plug_trace k (body_trace table)
  have installed := plug_trace k (lift_open (effect_trace value writerLookup))
  have opened : PrimStep (Entry.Allocation.Head table) (callExpr "main" (.val [.poison]))
      Sparse.empty (seq mainBody (cleanup value)) Sparse.empty [] := by
    have applyMain : (main value).apply (.val [.poison]) = seq mainBody (cleanup value) := by
      by_cases zero : value = 0 <;>
        simp [main, OpenCall.Function.apply, OpenCall.seq, mainBody, cleanup, zero, alignCode,
          closeCode, freeCode, atF, result, Expr.subst, Result.toExpr]
    rw [← applyMain]
    exact ⟨[], _, _, rfl, rfl, .entry (.openCall (.pure (.callPS entryLookup)))⟩
  exact ⟨_, _, opened, trace_append prologue installed⟩

theorem writer_result_prefix (value : Int) {table : OpenCall.Program}
    (entryLookup : table "main" = some (main value))
    (writerLookup : table "f" = some (callee value)) :
    Entry.Scheduled.Prefix table 13 (.inl (callExpr "main" (.val [.poison])), Sparse.empty)
      (.inl (seq publicArg.toExpr (cleanup value)), written value) := by
  apply Entry.Scheduled.of_steps (writer_result_steps value entryLookup writerLookup)
  rfl

theorem writer_prefix_of_lookup (value : Int) {table : OpenCall.Program}
    (entryLookup : table "main" = some (main value))
    (writerLookup : table "f" = some (callee value)) :
    Entry.Scheduled.Prefix table 14 (.inl (callExpr "main" (.val [.poison])), Sparse.empty)
      (.inl (cleanup value), written value) := by
  have finish : PrimStep (Entry.Allocation.Head table) (seq publicArg.toExpr (cleanup value))
      (written value) (cleanup value) (written value) [] :=
    ⟨[], _, _, rfl, rfl, .entry (.openCall (.pure (.letPS (r := publicArg) rfl)))⟩
  have run := trace_append (writer_result_steps value entryLookup writerLookup)
    (show Source.Steps _ 1 _ _ _ _ from ⟨_, _, finish, rfl, rfl⟩)
  refine Entry.Scheduled.of_steps (n := 14) run ?_
  by_cases zero : value = 0 <;> simp [cleanup, zero, closeCode, alignCode, seq, Expr.toResult]

theorem writer_prefix (value : Int) :
    Entry.Scheduled.Prefix (program value) 14 (.inl (callExpr "main" (.val [.poison])), Sparse.empty)
      (.inl (cleanup value), written value) :=
  writer_prefix_of_lookup value rfl rfl

theorem align_prefix :
    Entry.Scheduled.Prefix (program 10) 2 (.inl (cleanup 10), written 10) (.inl closeCode, written 0) := by
  have write : PrimStep (Entry.Allocation.Head (program 10)) (cleanup 10) (written 10)
      (seq (.val [.poison]) closeCode) (written 0) [] :=
    ⟨[.letRhs none closeCode], _, _, rfl, rfl, .entry (.openCall (align_head (program 10)))⟩
  have ignore : PrimStep (Entry.Allocation.Head (program 10)) (seq (.val [.poison]) closeCode)
      (written 0) closeCode (written 0) [] :=
    ⟨[], _, _, rfl, rfl, .entry (.openCall (.pure (.letPS (r := .val [.poison]) rfl)))⟩
  exact Entry.Scheduled.of_steps ⟨_, _, write, _, _, ignore, rfl, rfl⟩ rfl

private theorem snapshot (off : Int) :
    Tree.protectorEndAccesses (activeTree.map (Sparse.Item.project off)) protector =
      if off = address.2 then [(path, .write)] else [] := by
  by_cases here : off = address.2
  · subst off
    simp [Tree.protectorEndAccesses, Sparse.Item.project, Sparse.Item.effective,
      Sparse.ItemInfo.path, Entry.Allocation.root, activeChild, Activation.activateItem,
      Entry.reservedChild, Entry.newChild, retagProtector]
  · simp [Tree.protectorEndAccesses, Sparse.Item.project, Sparse.Item.effective,
      Sparse.ItemInfo.path, Entry.Allocation.root, activeChild, Activation.activateItem,
      Entry.reservedChild, Entry.newChild, retagProtector, here]

theorem covering : plan.Covers (written 0).blocks protector := by
  intro b tree found off nonempty
  rw [written_blocks] at found
  split at found
  · rename_i here
    cases found
    have offset : off = address.2 := by
      by_cases h : off = address.2
      · exact h
      · have empty : Tree.protectorEndAccesses (activeTree.map (Sparse.Item.project off)) protector = [] := by
          rw [snapshot]
          simp [h]
        exact (nonempty empty).elim
    exact ⟨List.mem_singleton.mpr here, List.mem_singleton.mpr offset⟩
  · cases found

theorem shape : ∀ b tree, (written 0).blocks b = some tree → ∀ off,
    ActivatedExit (tree.map (Sparse.Item.project off)) (written 0).calls protector (writerAt b off) := by
  intro b tree found off
  rw [written_blocks] at found
  split at found
  · rename_i there
    subst b
    cases found
    by_cases here : off = address.2
    · subst off
      refine ⟨by
        rw [snapshot]
        rfl, ?_, ?_⟩
      · intro via _ node member _
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl <;> rfl
      · intro via atVia node member cousin _
        have eq : path = via := by simpa [writerAt] using atVia
        subst via
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl <;> cases cousin
    · have apart : (address.1, off) ≠ address := fun eq => here (congrArg Prod.snd eq)
      exact ⟨by rw [snapshot]; simp [writerAt, apart, here],
        by simp [writerAt, apart], by simp [writerAt, apart]⟩
  · cases found

private theorem end_byte :
    endByte (activeTree.map (Sparse.Item.project 0)) (written 0).calls protector =
      some (some (activeTree.map (Sparse.Item.project 0))) := by
  let nodes : Tree := activeTree.map (Sparse.Item.project 0)
  have reads : nodes.protectorEndAccesses protector = [(path, .write)] := snapshot 0
  have step : nodes.accessNonChildren [1, 0] path .write = some nodes := by
    simp [nodes, Tree.accessNonChildren, Node.applyAccess, Sparse.Item.project,
      Sparse.ItemInfo.path, Sparse.Item.effective, Entry.Allocation.root, activeChild,
      Activation.activateItem, Entry.reservedChild, Entry.newChild, retagProtector,
      accessRelation, Relation.isFromAncestor, Relation.isLocal, applyAccessPerm,
      applyAccessPermInner, afterAccessInit]
  have sameCalls : (written 0).calls = [1, 0] := rfl
  change endByte nodes (written 0).calls protector = some (some nodes)
  simp [endByte, Tree.endCall, reads, sameCalls, step]

private theorem end_tree :
    endTree activeTree (written 0).calls protector [0] = some activeTree := by
  unfold endTree
  have patch : [0].mapM (fun off =>
      (endByte (activeTree.map (Sparse.Item.project off)) (written 0).calls protector).map (off, ·)) =
      some [(0, some (activeTree.map (Sparse.Item.project 0)))] := by
    have computed : endByte [root.project 0, activeChild.project 0] (written 0).calls protector =
        some (some [root.project 0, activeChild.project 0]) := end_byte
    simp [List.mapM_cons, computed]
  rw [patch]
  change some _ = some activeTree
  simp only [List.mapIdx_cons, List.mapIdx_nil]
  congr 2
  all_goals
    congr 2
    funext off
    by_cases here : off = 0
    · subst off
      rfl
    · have cmp : (off == (0 : Int)) = false := beq_eq_false_iff_ne.mpr here
      simp [List.lookup, cmp]; rfl

theorem close_access_stable :
    accessAll (written 0).blocks (written 0).calls protector plan = some (written 0).blocks := by
  have selected : (written 0).blocks address.1 = some activeTree := by rw [written_blocks, ite_eq_left rfl]
  unfold accessAll
  have patch : plan.blocks.mapM (fun b =>
      (endBlock ((written 0).blocks b) (written 0).calls protector (plan.offsets b)).map (b, ·)) =
      some [(address.1, some activeTree)] := by
    change (do
      let x ← (endBlock ((written 0).blocks address.1) (written 0).calls protector [0]).map (address.1, ·)
      some [x]) = _
    rw [selected]
    simp [endBlock, end_tree]
  rw [patch]
  apply congrArg some
  funext b
  rw [written_blocks]
  by_cases here : b = address.1
  · subst b
    rfl
  · have cmp : (b == address.1) = false := beq_eq_false_iff_ne.mpr here
    simp [List.lookup, here, cmp]
private theorem live : protector ∈ (written 0).calls := by decide

theorem close_leaf :
    SuffixStep (written 0) (exit protector) (.inl afterExit) closed :=
  suffix_step_exit_iff.mpr (step_exit_iff.mpr
    ⟨rfl, plan, (written 0).blocks, live, covering, close_access_stable, rfl⟩)

theorem close_canonical {next : Sparse.State} {out : Thread}
    (actual : SuffixStep (written 0) (exit protector) out next) : next = closed := by
  obtain ⟨_, p, b, _, cover, computed, rfl⟩ := step_exit_iff.mp (suffix_step_exit_iff.mp actual)
  cases accessAll_eq_of_covers cover covering computed close_access_stable
  rfl

theorem freed_cell : SingletonCell closed.heap address := by
  intro offset
  by_cases h : offset = address.2
  · subst offset
    decide
  · simp [closed, written, OpenCall.overwrite, protectedState, Entry.retagRoot, opened,
      Entry.initCall, allocated, Entry.Allocation.withCell, Sparse.empty, h]

theorem free_head :
    PrefixHead (.free (.place ⟨address, writerTag, 1⟩)) closed (.val [.poison]) freed [] := by
  have allocated : closed.blocks address.1 = some activeTree := by
    change (written 0).blocks address.1 = _
    rw [written_blocks, ite_eq_left rfl]
  exact .headImpure (.deallocBS freed_cell)
    (.deallocIS allocated (active_write [0]) (by
      intro item member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> rfl))

private theorem end_head
    (actual : SuffixStep (written 0) (exit protector) (.inl afterExit) closed) :
    BaseStep (.endCall (.val [.callId protector])) (written 0) (.val [.poison]) closed [] := by
  obtain ⟨_, plan, blocks, live, cover, run, endpoint⟩ := step_exit_iff.mp (suffix_step_exit_iff.mp actual)
  rw [endpoint]
  exact .headImpure (.endCallBS _) (.endCallIS live cover run)

private theorem end_invert {table : OpenCall.Program} {out : Source.Expr} {next : Sparse.State}
    (h : Entry.Scheduled.Head table (.endCall (.val [.callId protector])) (written 0) out next []) :
    out = .val [.poison] ∧ next = closed := by
  rcases h with (alloc | (pref | base) | load)
  · cases alloc with
    | entry ext =>
      cases ext with
      | copyBind red => cases red
      | openCall red => cases red with | pure p => cases p
  · cases pref with
    | headImpure expr _ => cases expr
  · cases base with
    | headImpure expr bor =>
      cases expr
      cases bor with
      | endCallIS _ cover computed =>
        cases accessAll_eq_of_covers cover covering computed close_access_stable
        exact ⟨rfl, rfl⟩
  · cases load with
    | copyBind red => cases red

private theorem free_invert {table : OpenCall.Program} {out : Source.Expr} {next : Sparse.State}
    (h : Entry.Scheduled.Head table (.free (.place ⟨address, writerTag, 1⟩)) closed out next []) :
    out = .val [.poison] ∧ next = freed := by
  rcases h with (alloc | (pref | base) | load)
  · cases alloc with
    | entry ext =>
      cases ext with
      | copyBind red => cases red
      | openCall red => cases red with | pure p => cases p
  · cases pref with
    | headImpure expr bor =>
      cases expr
      cases bor
      exact ⟨rfl, rfl⟩
  · cases base with
    | headImpure expr _ => cases expr
  · cases load with
    | copyBind red => cases red

private theorem forced_bind (table : OpenCall.Program) (tail : Source.Expr) (s : Sparse.State) :
    let e := seq (.val [.poison]) tail
    Entry.Scheduled.Step table s e (asThread tail) s ∧
      ∀ {next state}, Entry.Scheduled.Step table s e next state → (next, state) = (asThread tail, s) := by
  have prim : PrimStep (Entry.Allocation.Head table) (seq (.val [.poison]) tail) s tail s [] :=
    ⟨[], _, _, rfl, rfl, .entry (.openCall (.pure (.letPS (r := .val [.poison]) rfl)))⟩
  refine ⟨⟨tail, ⟨[], _, _, rfl, rfl, .inl (.entry (.openCall (.pure (.letPS (r := .val [.poison]) rfl))))⟩, rfl⟩, ?_⟩
  rintro next state ⟨out, other, rfl⟩
  cases Entry.Scheduled.primitive_unique prim other
  rfl

private theorem forced_effect {table : OpenCall.Program} {redex tail : Source.Expr} {s next : Sparse.State}
    (head : Entry.Scheduled.Head table redex s (.val [.poison]) next [])
    (inv : ∀ {out state}, Entry.Scheduled.Head table redex s out state [] → out = .val [.poison] ∧ state = next) :
    Entry.Scheduled.Step table s (seq redex tail) (.inl (seq (.val [.poison]) tail)) next ∧
      ∀ {out state}, Entry.Scheduled.Step table s (seq redex tail) out state →
        (out, state) = (.inl (seq (.val [.poison]) tail), next) := by
  refine ⟨⟨_, ⟨[.letRhs none tail], _, _, rfl, rfl, head⟩, rfl⟩, ?_⟩
  rintro _ state ⟨code, ⟨frames, focus, reduct, before, rfl, actual⟩, rfl⟩
  obtain ⟨rfl, rfl⟩ := Entry.Scheduled.focus_unique (k := [.letRhs none tail]) head actual before
  obtain ⟨rfl, rfl⟩ := inv actual
  rfl

theorem close_selected (table : OpenCall.Program)
    (closedStep : SuffixStep (written 0) (exit protector) (.inl afterExit) closed) :
    Concurrent.PoolStep (Entry.Scheduled.Step table) (checkpoint 0) 0 afterClose := by
  have selected := (forced_effect (table := table) (tail := freeCode)
    (.inr (.inl (.inr (end_head closedStep)))) end_invert).1
  exact .run rfl selected

theorem cleanup_prefix (table : OpenCall.Program)
    (closedStep : SuffixStep (written 0) (exit protector) (.inl afterExit) closed)
    (freeStep : PrefixHead (.free (.place ⟨address, writerTag, 1⟩)) closed (.val [.poison]) freed []) :
    Entry.Scheduled.Prefix table 4 (.inl closeCode, written 0) (.inr result, freed) := by
  obtain ⟨stepClose, uniqClose⟩ :=
    forced_effect (table := table) (tail := freeCode) (.inr (.inl (.inr (end_head closedStep)))) end_invert
  obtain ⟨stepBind, uniqBind⟩ := forced_bind table freeCode closed
  obtain ⟨stepFree, uniqFree⟩ :=
    forced_effect (table := table) (tail := result.toExpr) (.inr (.inl (.inl freeStep))) free_invert
  obtain ⟨stepReturn, uniqReturn⟩ := forced_bind table result.toExpr freed
  exact .advance (next := (.inl (seq (.val [.poison]) freeCode), closed)) stepClose uniqClose
    (.advance (next := (.inl freeCode, closed)) stepBind uniqBind
      (.advance (next := (.inl (seq (.val [.poison]) result.toExpr), freed)) stepFree uniqFree
        (.advance (next := (.inr result, freed)) stepReturn uniqReturn .done)))

theorem final_empty : freed.heap = Sparse.empty.heap ∧ freed.blocks = Sparse.empty.blocks ∧
    protector ∉ freed.calls := by
  refine ⟨?_, ?_, by decide⟩
  · funext loc
    by_cases here : loc = address <;> simp [freed, freeCell, closed, written, OpenCall.overwrite,
      protectedState, Entry.retagRoot, opened, Entry.initCall, allocated, Entry.Allocation.withCell, Sparse.empty, here]
  · funext b
    by_cases here : b = address.1 <;> simp [freed, freeCell, closed, written_blocks, Sparse.empty, here]

theorem closed_wf : Source.StateWF closed := by
  exact exit_preserves_stable_wf (written_wf 0) close_leaf rfl

/-- The concrete cleanup endpoint retains the physical well-formedness
obligation carried by the protected writer through close and free. -/
theorem freed_wf : Source.StateWF freed := by
  exact free_preserves_wf closed_wf freed_cell

theorem stop_wf : Source.StateWF stop.state := freed_wf

theorem stop_dead : CallResource.Public.Dead stop.state stop.state protector := by
  refine ⟨by decide, by decide, by decide, by decide⟩

theorem closed_dead : CallResource.Public.Dead closed closed protector := by
  refine ⟨by decide, by decide, by decide, by decide⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain
