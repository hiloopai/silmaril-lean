module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sparse.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint
open Example18
open Example18.OpenCall (Program seq)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation (literal_write_layout)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup (free_effect)
open ProtectedWrite

private theorem mapM_member {α : Type} {f : α → Option α} {old new : List α}
    (run : old.mapM f = some new) {item : α} (member : item ∈ old) :
    ∃ after ∈ new, f item = some after := by
  have aligned := List.mapM_eq_some_iff_forall₂.mp run
  clear run
  induction aligned with
  | nil => simp at member
  | cons step _ ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨_, .head _, step⟩
    · obtain ⟨after, mem, effect⟩ := ih member
      exact ⟨after, .tail _ mem, effect⟩

private theorem cousin_incomparable {a b : Tag} (rel : accessRelation a b = .cousin) :
    ¬ a <+: b ∧ ¬ b <+: a := by
  unfold accessRelation at rel
  split at rel
  · contradiction
  split at rel
  · contradiction
  split at rel
  · contradiction
  rename_i left right
  exact ⟨fun h => left (List.isPrefixOf_iff_prefix.mpr h),
    fun h => right (List.isPrefixOf_iff_prefix.mpr h)⟩

private theorem witness_blocks_read {tree : Sparse.Tree} {calls : List CallId}
    {via witness : Tag} {off : Int}
    (disabled : DisabledInPractice calls (tree.map (Sparse.Item.project off)) via witness) :
    ∃ item ∈ tree, item.readAt calls via off = none := by
  obtain ⟨_, inTree, path, parent, evidence⟩ := disabled
  obtain ⟨item, member, rfl⟩ := List.mem_map.mp inTree
  change item.info.path = witness at path
  have localRead : (accessRelation item.info.path via).isLocal = true :=
    (accessRelation_isLocal_iff ..).mpr (path.symm ▸ parent)
  have genuine (perm : (item.effective off).permission = .disabled) :
      ∃ blocked ∈ tree, Sparse.Item.readAt blocked calls via off = none :=
    ⟨item, member, by simp [Sparse.Item.readAt, applyAccessPerm, applyAccessPermInner, localRead, perm]⟩
  change IsDisabled calls (tree.map (Sparse.Item.project off)) witness (item.effective off) at evidence
  cases atByte : item.effective off with
  | mk init perm =>
    rw [atByte] at evidence
    cases evidence with
    | initialized => exact genuine (congrArg LazyPermission.permission atByte)
    | lazy reason =>
      cases reason with
      | disabled => exact genuine (congrArg LazyPermission.permission atByte)
      | cousin cousin perm present relation live active _ =>
        obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp present
        have inc := cousin_incomparable relation
        have foreign : (accessRelation other.info.path via).isLocal = false := by
          apply Bool.eq_false_iff.mpr
          intro localOther
          rcases List.prefix_or_prefix_of_prefix ((accessRelation_isLocal_iff ..).mp localOther) parent with first | second
          · exact inc.1 first
          · exact inc.2 second
        change protectorActive calls other.info.protector = true at live
        change other.effective off = ⟨.initialized, .active⟩ at active
        exact ⟨other, otherMem, by
          simp [Sparse.Item.readAt, applyAccessPerm, applyAccessPermInner,
            afterAccessInit, foreign, live, active]⟩

/-- A positive one-byte copy through an issued disabled tag fails on the actual
source state, even when the byte still exists in the heap. -/
theorem copy_none {s : Sparse.State} {tag : Sparse.NumericTag} {loc : Location}
    (disabled : Disabled s tag loc) : s.copy ⟨loc, tag, 1⟩ = none := by
  have borrow : s.blocks.read s.calls ⟨loc, tag, 1⟩ = none := by
    cases found : s.blocks loc.1 with
    | none => simp [Sparse.Blocks.read, found]
    | some tree =>
      have reasons := disabled.2
      rw [found] at reasons
      rcases reasons with missing | ⟨witness, blocked⟩
      · simp only [Sparse.Blocks.read, found, bind, Option.bind_some, missing, Bool.false_eq_true, ite_false]
      · obtain ⟨item, member, refused⟩ := witness_blocks_read blocked
        have itemFails : item.read s.calls (Sparse.tagPath (tree.map Sparse.Item.info) tag)
            (⟨loc, tag, 1⟩ : Sparse.Place).offsets = none := by
          simp [Sparse.Item.read, Sparse.Place.offsets, refused]
        have mapFails : tree.mapM (fun i => i.read s.calls (Sparse.tagPath (tree.map Sparse.Item.info) tag)
              (⟨loc, tag, 1⟩ : Sparse.Place).offsets) = none := by
          cases run : tree.mapM (fun i => i.read s.calls (Sparse.tagPath (tree.map Sparse.Item.info) tag)
              (⟨loc, tag, 1⟩ : Sparse.Place).offsets) with
          | none => rfl
          | some new =>
            obtain ⟨next, _, itemRun⟩ := mapM_member run member
            rw [itemFails] at itemRun
            cases itemRun
        simp [Sparse.Blocks.read, found, mapFails]
  simp [Sparse.State.copy, borrow]

/-- A missing allocation in a valid sparse state has no physical byte at any offset. -/
theorem heap_none_of_block_none {s : Sparse.State} {loc : Location}
    (valid : s.Valid) (missing : s.blocks loc.1 = none) : s.heap loc = none := by
  by_cases emptyByte : s.heap loc = none
  · exact emptyByte
  · obtain ⟨block, off⟩ := loc
    have present := (valid.metadata.sameBlocks block).mpr ⟨off, emptyByte⟩
    simp [Sparse.Blocks.layout, missing] at present

private theorem store_tree_effect {calls : List CallId} {old new : Sparse.Tree} {loc : Location}
    {via : Sparse.NumericTag}
    (run : write old calls ⟨loc, via, 1⟩ = some new) :
    ∃ writer, old.find? (fun item => item.info.tag == via) = some writer ∧
      old.mapM (writeItem calls writer.info.path [loc.2]) = some new := by
  unfold write at run
  simp only [Nat.one_ne_zero, ↓reduceIte] at run
  cases found : old.find? (fun item => item.info.tag == via) with
  | none => simp [found] at run
  | some writer => exact ⟨writer, rfl, by simpa [found, Sparse.Place.offsets] using run⟩

private theorem outside_unchanged {calls : List CallId} {via : Tag} {old new : Sparse.Tree}
    {offsets : List Int} {watched : Int} (outside : watched ∉ offsets)
    (run : old.mapM (writeItem calls via offsets) = some new) :
    old.map (Sparse.Item.project watched) = new.map (Sparse.Item.project watched) := by
  have aligned := List.mapM_eq_some_iff_forall₂.mp run
  clear run
  induction aligned with
  | nil => rfl
  | cons effect _ ih =>
    unfold writeItem at effect
    split at effect
    · cases effect
      simp [Sparse.Item.project, Sparse.Item.effective, outside, ih]
    · contradiction

private theorem mapped_write_info {calls : List CallId} {via : Tag} {old new : Sparse.Tree}
    {offsets : List Int} (run : old.mapM (writeItem calls via offsets) = some new) :
    new.map Sparse.Item.info = old.map Sparse.Item.info := by
  have aligned := List.mapM_eq_some_iff_forall₂.mp run
  clear run
  induction aligned with
  | nil => rfl
  | cons effect _ ih =>
    unfold writeItem at effect
    split at effect
    · cases effect
      simp [ih]
    · contradiction

/-- The actual sparse borrow-tree effect of writing a range preserves taint.
The checked Example 18 store head uses the singleton instance of this effect. -/
theorem preserve_write_range {s : Sparse.State} {p : Sparse.Place} {old next : Sparse.Tree}
    (before : s.blocks p.location.1 = some old) (run : write old s.calls p = some next)
    {tag : Sparse.NumericTag} {loc : Location} (disabled : Disabled s tag loc) :
    Disabled { s with blocks := replaceBlock s.blocks p.location.1 next } tag loc := by
  refine ⟨disabled.1, ?_⟩
  by_cases atBlock : loc.1 = p.location.1
  · have reasons := disabled.2
    rw [atBlock, before] at reasons
    simp only [replaceBlock, atBlock, ite_true]
    unfold write at run
    split at run
    · cases run
      exact reasons
    · cases found : old.find? (fun i => i.info.tag == p.tag) with
      | none => simp [found] at run
      | some writer =>
        simp only [found, bind, Option.bind_some] at run
        rw [mapped_write_info run]
        refine reasons.imp id fun ⟨witness, evidence⟩ => ⟨witness, ?_⟩
        by_cases covered : loc.2 ∈ p.offsets
        · exact CallResource.disabled_after_mapped_write_range (fun _ _ => rfl) run covered evidence
        · rw [← outside_unchanged covered run]
          exact evidence
  · simpa only [replaceBlock, atBlock, ite_false] using disabled.2

/-- The literal store preserves all outstanding disabled evidence, including
a pseudo-disabled ancestor on the written byte. -/
theorem preserve_store {s s' : Sparse.State} {program : Program} {loc watched : Location}
    {via tag : Sparse.NumericTag} {value : Int} {tail : Source.Expr} {out : Thread}
    (actual : Activation.Step program s
      (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer value])) tail) out s')
    (disabled : Disabled s tag watched) : Disabled s' tag watched := by
  obtain ⟨_, _, old, new, before, run, rfl⟩ := Activation.literal_store_step_iff.mp actual
  exact preserve_write_range before run disabled

/-- A successful foreign store genuinely disables the selected non-IM alias
at the written byte. The old numeric lookup fixes the alias path. -/
theorem disabled_by_store {s s' : Sparse.State} {program : Program} {loc : Location}
    {via tag : Sparse.NumericTag} {value : Int} {tail : Source.Expr} {out : Thread}
    {tree : Sparse.Tree} {writer alias : Sparse.Item}
    (actual : Activation.Step program s
      (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer value])) tail) out s')
    (before : s.blocks loc.1 = some tree)
    (writerAt : tree.find? (fun i => i.info.tag == via) = some writer)
    (aliasAt : tree.find? (fun i => i.info.tag == tag) = some alias)
    (foreign : (accessRelation alias.info.path writer.info.path).isLocal = false)
    (nonIM : (alias.effective loc.2).permission ≠ .reservedIM)
    (issued : tag < s.nextTag) : Disabled s' tag loc := by
  have layout := literal_write_layout actual
  obtain ⟨_, _, old, new, oldAt, run, rfl⟩ := Activation.literal_store_step_iff.mp actual
  cases before.symm.trans oldAt
  obtain ⟨found, lookup, mapped⟩ := store_tree_effect run
  cases writerAt.symm.trans lookup
  obtain ⟨changed, member, effect⟩ := mapM_member mapped (List.mem_of_find?_eq_some aliasAt)
  have info : changed.info = alias.info := by
    unfold writeItem at effect
    split at effect
    · cases effect; rfl
    · contradiction
  have gone : (changed.effective loc.2).permission = .disabled := by
    have applied : writeAt s.calls writer.info.path alias loc.2 = some (changed.effective loc.2) := by
      unfold writeItem at effect
      split at effect
      · rename_i success
        cases effect
        have present : (writeAt s.calls writer.info.path alias loc.2).isSome = true := by
          simpa using success
        cases result : writeAt s.calls writer.info.path alias loc.2 with
        | none => simp [result] at present
        | some perm => simp [Sparse.Item.effective, result]
      · contradiction
    rw [writeAt, Activation.foreign_write foreign] at applied
    split at applied
    · contradiction
    · simpa [nonIM] using congrArg LazyPermission.permission (Option.some.inj applied).symm
  have infos : new.map Sparse.Item.info = tree.map Sparse.Item.info := by
    have h := congrFun layout loc.1
    simpa [Sparse.Blocks.layout, replaceBlock, before] using h
  have path : Sparse.tagPath (tree.map Sparse.Item.info) tag = alias.info.path := by
    simp [Sparse.tagPath, List.find?_map, Function.comp_def, aliasAt]
  refine ⟨issued, ?_⟩
  have parent : alias.info.path <+: Sparse.tagPath (new.map Sparse.Item.info) tag := by
    rw [infos, path]
    exact List.prefix_refl _
  simp only [replaceBlock]
  refine .inr ⟨alias.info.path, _, List.mem_map.mpr ⟨changed, member, rfl⟩,
    congrArg Sparse.ItemInfo.path info, parent, ?_⟩
  change IsDisabled s.calls (new.map (Sparse.Item.project loc.2)) alias.info.path (changed.effective loc.2)
  cases h : changed.effective loc.2 with
  | mk init permission =>
    rw [h] at gone
    change permission = .disabled at gone
    subst permission
    cases init
    · exact .lazy .disabled
    · exact .initialized

/-- Real deallocation preserves all previously issued taint. On its block
the absent-allocation branch replaces any prior witness. -/
theorem preserve_free {s s' : Sparse.State} {loc watched : Location} {via tag : Sparse.NumericTag}
    (actual : PrefixHead (.free (.place ⟨loc, via, 1⟩)) s (.val [.poison]) s' [])
    (disabled : Disabled s tag watched) : Disabled s' tag watched := by
  rw [free_effect actual]
  refine ⟨disabled.1, ?_⟩
  by_cases atBlock : watched.1 = loc.1
  · simp [freeCell, atBlock]
  · simpa only [freeCell, atBlock, ite_false] using disabled.2

private theorem read_item_at {item next : Sparse.Item} {calls : List CallId}
    {via : Tag} {offsets : List Int} {off : Int}
    (run : item.read calls via offsets = some next) :
    next.info = item.info ∧
      (if off ∈ offsets then item.readAt calls via off = some (next.effective off)
       else next.effective off = item.effective off) := by
  unfold Sparse.Item.read at run
  split at run
  · rename_i all
    cases run
    refine ⟨rfl, ?_⟩
    by_cases covered : off ∈ offsets
    · have ok := List.all_eq_true.mp all off covered
      cases result : item.readAt calls via off with
      | none => simp [result] at ok
      | some perm => simp [Sparse.Item.effective, covered, result]
    · simp [Sparse.Item.effective, covered]
  · contradiction

private theorem disabled_after_read {old next : Sparse.Tree} {calls : List CallId}
    {via tag witness : Tag} {offsets : List Int} {off : Int}
    (run : old.mapM (fun item => item.read calls via offsets) = some next)
    (disabled : DisabledInPractice calls (old.map (Sparse.Item.project off)) tag witness) :
    DisabledInPractice calls (next.map (Sparse.Item.project off)) tag witness := by
  obtain ⟨_, atTree, path, parent, evidence⟩ := disabled
  obtain ⟨item, member, rfl⟩ := List.mem_map.mp atTree
  obtain ⟨nextItem, nextMember, step⟩ := mapM_member run member
  have info := (read_item_at (off := off) step).1
  have preserve (i j : Sparse.Item) (step : i.read calls via offsets = some j)
      (same : i.effective off = ⟨.initialized, .active⟩)
      (live : protectorActive calls i.info.protector = true) :
      j.effective off = ⟨.initialized, .active⟩ ∧
        (off ∈ offsets → (accessRelation i.info.path via).isLocal = true) := by
    have effect := (read_item_at (off := off) step).2
    by_cases covered : off ∈ offsets
    · simp only [covered, ite_true, Sparse.Item.readAt, same, live] at effect
      cases localRead : (accessRelation i.info.path via).isLocal
      · simp [applyAccessPerm, applyAccessPermInner, afterAccessInit, localRead] at effect
      · exact ⟨by simpa [applyAccessPerm, applyAccessPermInner, afterAccessInit, localRead]
          using effect.symm, fun _ => rfl⟩
    · exact ⟨(by simpa only [covered, ite_false] using effect : j.effective off = i.effective off).trans same, fun mem => (covered mem).elim⟩
  refine ⟨nextItem.project off, List.mem_map_of_mem nextMember, ?_, parent, ?_⟩
  · simpa only [Sparse.Item.project, info] using path
  change IsDisabled calls (next.map (Sparse.Item.project off)) witness (nextItem.effective off)
  change IsDisabled calls (old.map (Sparse.Item.project off)) witness (item.effective off) at evidence
  have literal (perm : (item.effective off).permission = .disabled) :
      IsDisabled calls (next.map (Sparse.Item.project off)) witness (nextItem.effective off) := by
    have effect := (read_item_at (off := off) step).2
    have gone : (nextItem.effective off).permission = .disabled := by
      by_cases covered : off ∈ offsets
      · simp only [covered, ite_true, Sparse.Item.readAt] at effect
        cases localRead : (accessRelation item.info.path via).isLocal
        · cases guard : protectorActive calls item.info.protector <;>
            cases init : (item.effective off).init <;>
            simp [applyAccessPerm, applyAccessPermInner, afterAccessInit,
              localRead, perm, guard, init] at effect
          all_goals exact (congrArg LazyPermission.permission effect).symm
        · simp [applyAccessPerm, applyAccessPermInner, localRead, perm] at effect
      · simp only [covered, ite_false] at effect
        simpa only [effect] using perm
    cases current : nextItem.effective off with
    | mk init permission =>
      rw [current] at gone
      change permission = .disabled at gone
      subst permission
      cases init
      · exact .lazy .disabled
      · exact .initialized
  cases current : item.effective off with
  | mk init permission =>
    rw [current] at evidence
    cases evidence with
    | initialized => exact literal (congrArg LazyPermission.permission current)
    | lazy reason =>
      cases reason with
      | disabled => exact literal (congrArg LazyPermission.permission current)
      | cousin cousin perm present relation live active nonIM =>
        obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp present
        obtain ⟨nextOther, nextOtherMem, otherStep⟩ := mapM_member run otherMem
        have otherInfo := (read_item_at (off := off) otherStep).1
        change protectorActive calls other.info.protector = true at live
        change other.effective off = ⟨.initialized, .active⟩ at active
        obtain ⟨active', localOther⟩ := preserve other nextOther otherStep active live
        have lazyResult : ∃ p, nextItem.effective off = ⟨.lazy, p⟩ ∧ p ≠ .reservedIM := by
          have effect := (read_item_at (off := off) step).2
          by_cases covered : off ∈ offsets
          · have foreign : (accessRelation item.info.path via).isLocal = false := by
              apply Bool.eq_false_iff.mpr
              intro localItem
              have inc := cousin_incomparable relation
              have left := (accessRelation_isLocal_iff ..).mp (localOther covered)
              have right := (accessRelation_isLocal_iff ..).mp localItem
              change item.info.path = witness at path
              rw [path] at right
              exact (List.prefix_or_prefix_of_prefix left right).elim inc.1 inc.2
            simp only [covered, ite_true, Sparse.Item.readAt, current] at effect
            have possible (p : Permission) (nonIM : p ≠ .reservedIM) (guard : Bool)
                (success : applyAccessPerm .read (accessRelation item.info.path via) guard
                  ⟨.lazy, p⟩ = some (nextItem.effective off)) :
                ∃ q, nextItem.effective off = ⟨.lazy, q⟩ ∧ q ≠ .reservedIM := by
              have finish {q : Permission} (perm : (⟨.lazy, q⟩ : LazyPermission) =
                  nextItem.effective off) (nonIM : q ≠ .reservedIM) :
                  ∃ q, nextItem.effective off = ⟨.lazy, q⟩ ∧ q ≠ .reservedIM :=
                ⟨q, perm.symm, nonIM⟩
              cases p with
              | reserved b =>
                cases b <;> exact finish (by simpa [applyAccessPerm, applyAccessPermInner,
                  afterAccessInit, foreign] using success) (by simp)
              | reservedIM => exact (nonIM rfl).elim
              | active =>
                cases guard <;> exact finish (by simpa [applyAccessPerm, applyAccessPermInner,
                  afterAccessInit, foreign] using success) (by simp)
              | frozen | disabled =>
                exact finish (by simpa [applyAccessPerm, applyAccessPermInner,
                  afterAccessInit, foreign] using success) (by simp)
            exact possible permission nonIM _ effect
          · simp only [covered, ite_false] at effect
            exact ⟨permission, effect.trans current, nonIM⟩
        obtain ⟨p, updated, nonIM'⟩ := lazyResult
        rw [updated]
        exact .lazy (.cousin (nextOther.project off) p (List.mem_map_of_mem nextOtherMem)
          (by simpa only [Sparse.Item.project, otherInfo] using relation)
          (by simpa only [Sparse.Item.project, otherInfo] using live) active' nonIM')

private theorem preserve_read_blocks {s : Sparse.State} {next : Sparse.Blocks}
    {p : Sparse.Place} {tag : Sparse.NumericTag} {loc : Location}
    (run : s.blocks.read s.calls p = some next)
    (disabled : Disabled s tag loc) : Disabled { s with blocks := next } tag loc := by
  have layout := Sparse.Blocks.read_preserves_layout _ _ _ _ run
  refine ⟨disabled.1, ?_⟩
  unfold Sparse.Blocks.read at run
  cases before : s.blocks p.location.1 with
  | none => simp [before] at run
  | some tree =>
    simp only [before, bind, Option.bind_some] at run
    split at run
    · cases mapped : tree.mapM (fun item => item.read s.calls
          (Sparse.tagPath (tree.map Sparse.Item.info) p.tag) p.offsets) with
      | none => simp [mapped] at run
      | some after =>
        simp only [mapped, Option.bind_some, pure, Option.some.injEq] at run
        subst next
        by_cases block : loc.1 = p.location.1
        · have info : after.map Sparse.Item.info = tree.map Sparse.Item.info := by
            simpa [Sparse.Blocks.layout, before] using congrFun layout p.location.1
          have reasons := disabled.2
          rw [block, before] at reasons
          simp only [block, ite_true, info]
          exact reasons.imp id fun ⟨witness, evidence⟩ =>
            ⟨witness, disabled_after_read mapped evidence⟩
        · simpa only [block, ite_false] using disabled.2
    · contradiction

/-- Actual range-copy reductions preserve the registered disabled evidence. -/
theorem preserve_copy {s s' : Sparse.State} {e e' : Source.Expr} {spawned : List Source.Expr}
    (actual : Source.CopyBindHead e s e' s' spawned) {tag : Sparse.NumericTag} {loc : Location}
    (disabled : Disabled s tag loc) : Disabled s' tag loc := by
  cases actual with
  | copyPositive _ _ access => exact preserve_read_blocks access disabled
  | copyZero | bind => exact disabled

private theorem preserve_alloc_cell {s : Sparse.State} {block : Block} {value : Sparse.Scalar}
    {tag : Sparse.NumericTag} {loc : Location} (_before : s.blocks block = none)
    (disabled : Disabled s tag loc) : Disabled (Entry.Allocation.withCell s block value) tag loc := by
  have distinct : s.nextTag ≠ tag := (Nat.ne_of_lt disabled.1).symm
  refine ⟨Nat.lt_succ_of_lt disabled.1, ?_⟩
  by_cases atBlock : loc.1 = block
  · simp [Entry.Allocation.withCell, Entry.Allocation.root, replaceBlock, atBlock, distinct]
  · simpa only [Entry.Allocation.withCell, replaceBlock, atBlock, ite_false] using disabled.2

/-- A fresh scalar allocation can reuse an absent block. Its singleton root
has the old next-tag counter, which exceeds every registered tag. -/
theorem preserve_alloc {s s' : Sparse.State} {program : Program} {out : Source.Expr}
    (actual : Entry.Allocation.Head program (.alloc 1) s out s' [])
    {tag : Sparse.NumericTag} {loc : Location} (disabled : Disabled s tag loc) : Disabled s' tag loc := by
  cases actual with
  | alloc _ absent => exact preserve_alloc_cell absent disabled
  | entry step =>
    cases step with
    | copyBind step => cases step
    | openCall step => cases step; exact disabled
private theorem insertChild_split (tree : Sparse.Tree) (parent child : Sparse.Item) :
    Entry.insertChild parent child tree = tree ∨
      ∃ before after : Sparse.Tree, tree = before ++ after ∧
        Entry.insertChild parent child tree = before ++ child :: after := by
  let earlier := fun (item : Sparse.Item) => item.info.tag != parent.info.tag
  unfold Entry.insertChild
  dsimp only
  generalize span : tree.dropWhile earlier = suffix
  cases suffix with
  | nil => exact .inl rfl
  | cons found rest =>
    refine .inr ⟨tree.takeWhile earlier ++ found :: rest.takeWhile (Entry.beforeChildren parent),
      rest.dropWhile (Entry.beforeChildren parent), ?_, by simp [List.append_assoc, earlier]⟩
    calc
      tree = tree.takeWhile earlier ++ found :: rest := by
        rw [← span, List.takeWhile_append_dropWhile]
      _ = _ := by simp [List.append_assoc, List.takeWhile_append_dropWhile]

private theorem disabled_insertChild {s : Sparse.State} {b : Block} {tree : Sparse.Tree}
    {parent : Sparse.Item} {call : CallId} {tag : Sparse.NumericTag} {loc : Location}
    (before : s.blocks b = some tree) (disabled : Disabled s tag loc) :
    Disabled { s with blocks := replaceBlock s.blocks b (
      (Entry.insertChild parent (Entry.newChild parent.info.path s.nextTag call) tree)) } tag loc := by
  refine ⟨disabled.1, ?_⟩
  by_cases atBlock : loc.1 = b
  · have reasons := disabled.2
    rw [atBlock, before] at reasons
    simp only [replaceBlock, atBlock, ite_true]
    let child := Entry.newChild parent.info.path s.nextTag call
    rcases insertChild_split tree parent child with same | ⟨pre, post, split, inserted⟩
    · rw [show Entry.insertChild parent (Entry.newChild parent.info.path s.nextTag call) tree = tree
          from same]
      exact reasons
    · rw [show Entry.insertChild parent (Entry.newChild parent.info.path s.nextTag call) tree =
          pre ++ child :: post from inserted]
      rw [split] at reasons
      have fresh : (child.info.tag == tag) = false := by
        simpa [child, Entry.newChild] using (Nat.ne_of_lt disabled.1).symm
      have path : Sparse.tagPath ((pre ++ child :: post).map Sparse.Item.info) tag =
          Sparse.tagPath ((pre ++ post).map Sparse.Item.info) tag := by
        simp [Sparse.tagPath, List.find?_append, fresh]
      rw [path]
      rcases reasons with missing | ⟨witness, node, member, atPath, ancestor, evidence⟩
      · left
        simpa [List.any_append, fresh] using missing
      · right
        have retained : ∀ n ∈ (pre ++ post).map (Sparse.Item.project loc.2),
            n ∈ (pre ++ child :: post).map (Sparse.Item.project loc.2) := by
          intro n member
          simp only [List.map_append, List.map_cons, List.mem_append] at member ⊢
          exact member.imp id (List.mem_cons_of_mem _)
        refine ⟨witness, node, retained _ member, atPath, ancestor, ?_⟩
        generalize node.perm = permission at evidence ⊢
        cases evidence with
        | initialized => exact .initialized
        | lazy reason =>
          cases reason with
          | disabled => exact .lazy .disabled
          | cousin other p present related live active nonIM =>
            exact .lazy (.cousin other _ (retained _ present) related live active nonIM)
  · simpa only [replaceBlock, atBlock, ite_false] using disabled.2

/-- A physical mutable function-entry retag preserves the old numeric
lookup, then performs a successful implicit read through the new child. -/
theorem preserve_retag {s s' : Sparse.State} {whereAt : Location}
    {old tag : Sparse.NumericTag} {call : CallId} {loc : Location}
    (actual : Entry.retag s whereAt old call = some s') (disabled : Disabled s tag loc) :
    Disabled s' tag loc := by
  unfold Entry.retag at actual
  split at actual
  · contradiction
  · cases before : s.blocks whereAt.1 with
    | none => simp [before] at actual
    | some tree =>
      simp only [before, bind, Option.bind_some] at actual
      cases found : tree.find? (fun item => item.info.tag == old) with
      | none => simp [found] at actual
      | some parent =>
        simp only [found, Option.bind_some] at actual
        split at actual
        · contradiction
        · cases access : (replaceBlock s.blocks whereAt.1
              (Entry.insertChild parent (Entry.newChild parent.info.path s.nextTag call) tree)).read
              s.calls ⟨whereAt, s.nextTag, 1⟩ with
          | none => simp [access] at actual
          | some blocks =>
            simp only [access, Option.bind_some, pure, Option.some.injEq] at actual
            subst s'
            let inserted := { s with blocks := replaceBlock s.blocks whereAt.1 (
                Entry.insertChild parent (Entry.newChild parent.info.path s.nextTag call) tree) }
            have carried := preserve_read_blocks (s := inserted) access
              (disabled_insertChild (parent := parent) (call := call) before disabled)
            exact ⟨Nat.lt_succ_of_lt disabled.1, carried.2⟩

/-- Transport taint through the physical end-call fold in the activated
fragment. Each byte has an empty snapshot or one implicit protected write. -/
theorem preserve_endCall {s s' : Sparse.State} {call : CallId} {plan : ProtectorEnd.EndPlan}
    {writer : Block → Int → Option Tag} (cover : plan.Covers s.blocks call)
    (shape : ∀ b tree, s.blocks b = some tree → ∀ off,
      ProtectorEnd.ActivatedExit (tree.map (Sparse.Item.project off)) s.calls call (writer b off))
    (actual : ProtectorEnd.endCall s call plan = some s')
    {tag : Sparse.NumericTag} {loc : Location} (disabled : Disabled s tag loc) :
    Disabled s' tag loc := by
  unfold ProtectorEnd.endCall at actual
  split at actual
  · contradiction
  · rename_i live
    have active : call ∈ s.calls := by simpa using live
    cases access : ProtectorEnd.accessAll s.blocks s.calls call plan with
    | none => simp [access] at actual
    | some blocks =>
      simp only [access, bind, Option.bind_some, pure, Option.some.injEq] at actual
      subst s'
      obtain ⟨step, coversByte⟩ := ProtectorEnd.accessAll_at cover access loc.1
      refine ⟨disabled.1, ?_⟩
      cases present : s.blocks loc.1 with
      | none =>
        have vacant : blocks loc.1 = none := by
          simpa [ProtectorEnd.endBlock, present] using step.symm
        simp [vacant]
      | some tree =>
        let offsets := if loc.1 ∈ plan.blocks then plan.offsets loc.1 else []
        change ProtectorEnd.endBlock (s.blocks loc.1) s.calls call offsets = some (blocks loc.1) at step
        cases blockStep : ProtectorEnd.endTree tree s.calls call offsets with
        | none =>
          rw [present] at step
          simp [ProtectorEnd.endBlock, blockStep] at step
        | some after =>
          have reduced : ProtectorEnd.endBlock (s.blocks loc.1) s.calls call offsets = some (some after) := by
            simp [ProtectorEnd.endBlock, present, blockStep]
          have afterAt := Option.some.inj (step.symm.trans reduced)
          have info := ProtectorEnd.endTree_preserves_info blockStep
          have projected := ProtectorEnd.endTree_projects active (shape loc.1 tree present)
            (coversByte tree present) blockStep loc.2
          have reasons := disabled.2
          rw [present] at reasons
          simp only [afterAt, info]
          exact reasons.imp id fun ⟨witness, evidence⟩ =>
            ⟨witness, ProtectorEnd.disabled_after_endCall active (shape loc.1 tree present loc.2)
              projected evidence⟩

/-- Preserve disabled evidence along each admitted physical source transition. -/
theorem preserve {s s' : Sparse.State} (step : PhysicalStep s s')
    {tag : Sparse.NumericTag} {loc : Location} (disabled : Disabled s tag loc) :
    Disabled s' tag loc := by
  cases step with
  | copy actual => exact preserve_copy actual disabled
  | store actual => exact preserve_store actual disabled
  | free actual => exact preserve_free actual disabled
  | retag actual => exact preserve_retag actual disabled
  | alloc actual => exact preserve_alloc actual disabled
  | @close call out writer actual shape =>
    obtain ⟨_, plan, blocks, live, cover, run, rfl⟩ := Example18.step_exit_iff.mp actual
    have endCall : ProtectorEnd.endCall s call plan =
        some { s with blocks, calls := s.calls.filter (· != call) } := by
      simp [ProtectorEnd.endCall, live, run]
    exact preserve_endCall cover shape endCall disabled


end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint
