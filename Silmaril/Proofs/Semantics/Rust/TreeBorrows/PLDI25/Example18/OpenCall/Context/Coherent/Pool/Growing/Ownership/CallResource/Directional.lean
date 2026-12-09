module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Control
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Physical
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Disabled

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program overwrite seq)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed (ReservedControl)
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView
  (item_effect write_member)
open ProtectedWrite
open ProtectorEnd (BlockEqual BlocksEqual)

private theorem metadata {calls : List CallId} {st tt : Sparse.Tree} (related : SparseTreeEqual calls .forwards st tt) :
    st.map (fun item => (item.info.path, item.info.protector)) =
      tt.map (fun item => (item.info.path, item.info.protector)) := by
  simpa [List.map_map, Function.comp_def, Sparse.Item.project] using (related 0).metadata

private theorem writer_path {st tt : Sparse.Tree} {a b : Sparse.Item} {tag : Sparse.NumericTag}
    (same : st.map (fun item => item.info.path) = tt.map (fun item => item.info.path))
    (sourceFound : st.find? (fun item => item.info.tag == tag) = some a)
    (targetFound : tt.find? (fun item => item.info.tag == tag) = some b) :
    a.info.path = b.info.path := by
  have eq := congrArg (List.find? (fun path => path.getLast? == some tag)) same
  simpa [List.find?_map, Function.comp_def, Sparse.ItemInfo.path, sourceFound, targetFound] using eq

private theorem path_from_metadata {st tt : Sparse.Tree}
    (same : st.map (fun item => (item.info.path, item.info.protector)) =
      tt.map (fun item => (item.info.path, item.info.protector))) :
    st.map (fun item => item.info.path) = tt.map (fun item => item.info.path) := by
  simpa [List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) same

private theorem perm_init {calls : List CallId} {left right : Tree} {tag : Tag}
    {protector : Option Protector} {a b : LazyPermission}
    (related : PermEqUpTo calls left right tag protector .forwards a b) : a.init = b.init := by
  cases related <;> first | rfl | assumption

private theorem init_as_related {calls : List CallId} {st tt : Sparse.Tree}
    (related : SparseTreeEqual calls .forwards st tt) {a b : Sparse.Item} {off : Int}
    (sourceMem : a ∈ st) (targetMem : b ∈ tt) (path : a.info.path = b.info.path) :
    a.info.protector = b.info.protector ∧ (a.effective off).init = (b.effective off).init := by
  obtain ⟨prot, permission⟩ := (related off).permissions (a.project off) (List.mem_map_of_mem sourceMem)
    (b.project off) (List.mem_map_of_mem targetMem) path
  exact ⟨prot, perm_init permission⟩

private theorem selected_relation {s t : Sparse.State} {loc : Location} {st tt : Sparse.Tree}
    (related : BlocksEqual s.calls s.blocks t.blocks)
    (sourceBlock : s.blocks loc.1 = some st) (targetBlock : t.blocks loc.1 = some tt) :
    SparseTreeEqual s.calls .forwards st tt := by
  simpa only [sourceBlock, targetBlock, BlockEqual] using related loc.1

theorem clear_directional {s t : Sparse.State} {loc : Location} {tag : Sparse.NumericTag}
    {sourceOld targetOld : Sparse.Scalar}
    (related : BlocksEqual s.calls s.blocks t.blocks)
    (guards : SelectedGuardsAgree t s loc.1)
    (sourceControl : ReservedControl s loc tag sourceOld)
    (targetControl : ReservedControl t loc tag targetOld)
    (clear : ForeignClear s loc tag) : ForeignClear t loc tag := by
  obtain ⟨_, st, sw, atSource, sourceFound, _, _⟩ := sourceControl
  obtain ⟨_, tt, tw, atTarget, targetFound, _, _⟩ := targetControl
  have treeRel := selected_relation related atSource atTarget
  have same := metadata treeRel
  have via := writer_path (path_from_metadata same) sourceFound targetFound
  intro tree writer item atBlock found mem foreign
  cases Option.some.inj (atTarget.symm.trans atBlock)
  cases Option.some.inj (targetFound.symm.trans found)
  have member := List.mem_map_of_mem (f := fun z : Sparse.Item => (z.info.path, z.info.protector)) mem
  rw [← same] at member
  obtain ⟨before, sourceMem, sameNode⟩ := List.mem_map.mp member
  obtain ⟨path, prot⟩ := Prod.mk.inj sameNode
  have sourceForeign : (accessRelation before.info.path sw.info.path).isLocal = false := by
    simpa only [path, via] using foreign
  have init := (init_as_related treeRel (off := loc.2) sourceMem mem path).2
  rcases clear atSource sourceFound sourceMem sourceForeign with lazy | inactive
  · exact .inl (init.symm.trans lazy)
  · have guard := guards atSource sourceMem
    rw [prot] at guard inactive
    exact .inr (guard.trans inactive)

private theorem mapM_projection {α β : Type} {f : α → Option α} {xs ys : List α}
    (run : xs.mapM f = some ys) (project : α → β)
    (same : ∀ {a b}, f a = some b → project a = project b) : xs.map project = ys.map project := by
  induction xs generalizing ys with
  | nil => cases run; rfl
  | cons x rest ih =>
    cases h : f x with
    | none => simp [List.mapM_cons, h] at run
    | some y =>
      cases tail : rest.mapM f with
      | none => simp [List.mapM_cons, h, tail] at run
      | some next =>
        simp [List.mapM_cons, h, tail] at run
        subst ys
        simp only [List.map_cons, same h, ih tail]

private theorem successful_local {rel : Relation} {guard : Bool} {before after : LazyPermission}
    (localAccess : rel.isLocal = true) (run : applyAccessPerm .write rel guard before = some after) :
    after = ⟨.initialized, .active⟩ := by
  obtain ⟨perm, init, _⟩ := (applyAccessPerm_eq_some_iff ..).mp run
  have newInit := init.mpr (.inr localAccess)
  have newPerm : after.permission = .active := by
    cases h : before.permission with
    | reserved conflicted => cases conflicted <;> cases guard <;>
        simp [applyAccessPermInner, localAccess, h] at perm ⊢ <;> exact perm.symm
    | active | frozen | disabled | reservedIM =>
      simp [applyAccessPermInner, localAccess, h] at perm ⊢ <;> exact perm.symm
  cases after
  simp_all

private theorem written_permission {rel : Relation} {guard : Bool} {a b a' b' : LazyPermission}
    (init : a.init = b.init)
    (sameInterior : a.permission = .reservedIM ↔ b.permission = .reservedIM)
    (sourceStep : applyAccessPerm .write rel guard a = some a')
    (targetStep : applyAccessPerm .write rel guard b = some b') : a' = b' := by
  cases localAccess : rel.isLocal with
  | true =>
    exact (successful_local localAccess sourceStep).trans (successful_local localAccess targetStep).symm
  | false =>
    have matchPerm : (if a.permission == .reservedIM then Permission.reservedIM else .disabled) =
        (if b.permission == .reservedIM then Permission.reservedIM else .disabled) ∨ guard = true := by
      cases guard with
      | true => exact .inr rfl
      | false => exact .inl (by simp only [beq_iff_eq, sameInterior])
    have access :
        applyAccessPerm .write rel guard a = applyAccessPerm .write rel guard b := by
      rw [Activation.foreign_write localAccess, Activation.foreign_write localAccess]
      rcases matchPerm with eq | guarded
      · cases guard <;> cases a <;> cases b <;> simp_all
      · simp [guarded, init]
    exact Option.some.inj (sourceStep.symm.trans (access.trans targetStep))

private theorem written_init {rel : Relation} {guard : Bool} {a b a' b' : LazyPermission}
    (init : a.init = b.init)
    (sourceStep : applyAccessPerm .write rel guard a = some a')
    (targetStep : applyAccessPerm .write rel guard b = some b') : a'.init = b'.init := by
  have sourceInit := ((applyAccessPerm_eq_some_iff ..).mp sourceStep).2.1
  have targetInit := ((applyAccessPerm_eq_some_iff ..).mp targetStep).2.1
  rw [init] at sourceInit
  have aligned := sourceInit.trans targetInit.symm
  cases hA : a'.init <;> cases hB : b'.init <;> simp_all

private theorem restore_tree {s t : Sparse.State} {loc : Location} {tag : Sparse.NumericTag}
    {st tt sn tn : Sparse.Tree} {sw tw : Sparse.Item}
    (related : SparseTreeEqual s.calls .forwards st tt)
    (guards : SelectedGuardsAgree t s loc.1)
    (sourceBlock : s.blocks loc.1 = some st)
    (sourceFound : st.find? (fun item => item.info.tag == tag) = some sw)
    (targetFound : tt.find? (fun item => item.info.tag == tag) = some tw)
    (sourceRun : st.mapM (writeItem s.calls sw.info.path [loc.2]) = some sn)
    (targetRun : tt.mapM (writeItem t.calls tw.info.path [loc.2]) = some tn) :
    SparseTreeEqual s.calls .forwards sn tn := by
  have aligned := metadata related
  have via := writer_path (path_from_metadata aligned) sourceFound targetFound
  have targetGuards : ∀ item ∈ tt, protectorActive t.calls item.info.protector =
      protectorActive s.calls item.info.protector := by
    intro item mem
    have member := List.mem_map_of_mem (f := fun z : Sparse.Item => (z.info.path, z.info.protector)) mem
    rw [← aligned] at member
    obtain ⟨before, sourceMem, sameNode⟩ := List.mem_map.mp member
    have sameProtector := (Prod.mk.inj sameNode).2
    rw [← sameProtector]
    exact guards sourceBlock sourceMem
  intro off
  by_cases selected : off = loc.2
  · subst off
    refine ⟨?_, ?_⟩
    · have sourceMeta := mapM_projection sourceRun (fun item => (item.info.path, item.info.protector))
        (fun step => congrArg (fun info : Sparse.ItemInfo => (info.path, info.protector)) (item_effect step).1)
      have targetMeta := mapM_projection targetRun (fun item => (item.info.path, item.info.protector))
        (fun step => congrArg (fun info : Sparse.ItemInfo => (info.path, info.protector)) (item_effect step).1)
      simpa [List.map_map, Function.comp_def, Sparse.Item.project] using
        sourceMeta.symm.trans ((metadata related).trans targetMeta)
    · intro a aMem b bMem path
      obtain ⟨an, anMem, rfl⟩ := List.mem_map.mp aMem
      obtain ⟨bn, bnMem, rfl⟩ := List.mem_map.mp bMem
      obtain ⟨ao, aoMem, aStep⟩ := write_member sourceRun an anMem
      obtain ⟨bo, boMem, bStep⟩ := write_member targetRun bn bnMem
      obtain ⟨aInfo, _, aResult⟩ := item_effect aStep
      obtain ⟨bInfo, _, bResult⟩ := item_effect bStep
      have oldPath : ao.info.path = bo.info.path := by
        simpa only [Sparse.Item.project, aInfo, bInfo] using path
      obtain ⟨prot, oldPerm⟩ := (related loc.2).permissions
        (ao.project loc.2) (List.mem_map_of_mem aoMem) (bo.project loc.2) (List.mem_map_of_mem boMem) oldPath
      have init := perm_init oldPerm
      have active := guards sourceBlock aoMem
      have effectA := aResult loc.2 (.head _)
      have effectB := bResult loc.2 (.head _)
      unfold writeAt at effectA effectB
      change ao.info.protector = bo.info.protector at prot
      rw [← oldPath, ← via, ← prot, active] at effectB
      refine ⟨by simpa only [Sparse.Item.project, aInfo, bInfo] using prot, ?_⟩
      change PermEqUpTo _ _ _ an.info.path an.info.protector _ (an.effective loc.2) (bn.effective loc.2)
      rw [← aInfo]
      rcases interior_or_disabled oldPerm with equalClass | ⟨witness, leftOff, rightOff⟩
      · have samePerm := written_permission init equalClass effectA effectB
        rw [samePerm]
        exact .refl _
      · exact .disabledParent witness
          (disabled_after_mapped_write (fun _ _ => rfl) sourceRun leftOff)
          (disabled_after_mapped_write targetGuards targetRun rightOff)
          (written_init init effectA effectB)
  · have outside : off ∉ [loc.2] := by simpa using selected
    have sourceSame := mapM_projection sourceRun (Sparse.Item.project off) (fun step => by
      obtain ⟨info, untouched, _⟩ := item_effect step
      simp [Sparse.Item.project, info, untouched off outside])
    have targetSame := mapM_projection targetRun (Sparse.Item.project off) (fun step => by
      obtain ⟨info, untouched, _⟩ := item_effect step
      simp [Sparse.Item.project, info, untouched off outside])
    rw [← sourceSame, ← targetSame]
    exact related off

private theorem literal_write_map {tree next : Sparse.Tree} {calls : List CallId}
    {loc : Location} {tag : Sparse.NumericTag}
    (writing : write tree calls ⟨loc, tag, 1⟩ = some next) :
    ∃ writer, tree.find? (fun item => item.info.tag == tag) = some writer ∧
      tree.mapM (writeItem calls writer.info.path [loc.2]) = some next := by
  cases found : tree.find? (fun item => item.info.tag == tag) with
  | none => simp [write, found] at writing
  | some writer => exact ⟨writer, rfl, by simpa [write, found, Sparse.Place.offsets] using writing⟩

variable {targetProgram sourceProgram : Program} {t s t' s' : Sparse.State}
variable {loc : Location} {tag : Sparse.NumericTag} {targetValue sourceValue : Int}
variable {targetTail sourceTail : Source.Expr} {targetOut sourceOut : Thread}

theorem blocks_after_activation (related : BlocksEqual s.calls s.blocks t.blocks)
    (guards : SelectedGuardsAgree t s loc.1)
    (sourceStep : Activation.Step sourceProgram s
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer sourceValue])) sourceTail) sourceOut s')
    (targetStep : Activation.Step targetProgram t
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer targetValue])) targetTail) targetOut t') :
    BlocksEqual s'.calls s'.blocks t'.blocks := by
  obtain ⟨_, _, _, _, atSource, sourceWrite, rfl⟩ := Activation.literal_store_step_iff.mp sourceStep
  obtain ⟨_, _, _, _, atTarget, targetWrite, rfl⟩ := Activation.literal_store_step_iff.mp targetStep
  obtain ⟨_, sourceFound, snRun⟩ := literal_write_map sourceWrite
  obtain ⟨_, targetFound, tnRun⟩ := literal_write_map targetWrite
  intro block
  by_cases hit : block = loc.1
  · subst block
    simpa [overwrite, replaceBlock, BlockEqual] using
      restore_tree (selected_relation related atSource atTarget) guards atSource
        sourceFound targetFound snRun tnRun
  · simpa [overwrite, replaceBlock, hit] using related block

theorem match_activation {c : CallId} {sourceOld targetOld : Sparse.Scalar}
    (related : BlocksEqual s.calls s.blocks t.blocks)
    (guards : SelectedGuardsAgree t s loc.1)
    (targetProtected : ProtectedAt t c tag loc)
    (sourceControl : ReservedControl s loc tag sourceOld) (targetControl : ReservedControl t loc tag targetOld)
    (sourceStep : Activation.Step sourceProgram s
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer sourceValue])) sourceTail) sourceOut s') :
    ∃ next, Activation.Step targetProgram t
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer targetValue])) targetTail)
      (.inl (seq (.val [.poison]) targetTail)) next ∧
      BlocksEqual s'.calls s'.blocks next.blocks := by
  have clear : ForeignClear t loc tag :=
    clear_directional related guards sourceControl targetControl (clear_of_step sourceStep)
  obtain ⟨next, step⟩ := reserved_step targetProtected targetControl clear
  exact ⟨next, step, blocks_after_activation related guards sourceStep step⟩

theorem state_after_activation {scalar : Sparse.Scalar → Sparse.Scalar → Prop} {view : HeapletView} {owners : CallMap}
    {c : CallId} {payload : List (Tag × Location)}
    (related : StateRel scalar view owners t s)
    (entry : owners c = some payload) (owned : (s.blocks.layout.path loc.1 tag, loc) ∈ payload)

    (sourceStep : Activation.Step sourceProgram s
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer sourceValue])) sourceTail) sourceOut s')
    (targetStep : Activation.Step targetProgram t
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer targetValue])) targetTail) targetOut t') :
    StateRel scalar (activatedView view (s.blocks.layout.path loc.1 tag) loc) owners t' s' := by
  have guards : SelectedGuardsAgree t s loc.1 := fun _ _ => by rw [related.calls]
  have blocks := blocks_after_activation related.blocks guards sourceStep targetStep
  obtain ⟨_, _, _, _, _, _, rfl⟩ := Activation.literal_store_step_iff.mp sourceStep
  obtain ⟨_, _, _, _, _, _, rfl⟩ := Activation.literal_store_step_iff.mp targetStep
  refine ⟨?_, blocks, related.nextTag, related.nextCall, related.calls, ?_, related.live, related.uniqueOwner⟩
  · intro l
    by_cases hit : l = loc
    · subst l
      simp [overwrite]
    · simpa [overwrite, hit] using related.heapDomain l
  · intro l allocated
    by_cases hit : l = loc
    · subst l
      exact .inr (.inr ⟨c, s.blocks.layout.path loc.1 tag, payload, .inr ⟨rfl, rfl⟩, entry, owned⟩)
    · have old : (t.heap l).isSome = true := by simpa [overwrite, hit] using allocated
      rcases related.heap l old with publicByte | privateAt
      · exact .inl (by simpa [PublicAt, overwrite, hit] using publicByte)
      · right
        rcases privateAt with localAt | ⟨owner, tracked, held, active, found, member⟩
        · exact .inl localAt
        · exact .inr ⟨owner, tracked, held, .inl active, found, member⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource
