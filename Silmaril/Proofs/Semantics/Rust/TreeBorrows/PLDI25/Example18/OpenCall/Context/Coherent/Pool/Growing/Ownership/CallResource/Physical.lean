module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Control
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.Control

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program overwrite seq)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView (Live)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed (ReservedControl)
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView (item_effect write_map)
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed (find_after_write)
open ProtectedWrite (write writeAt writeItem)
open Iris.Std.PartialMap

theorem protected_of_lookup {table : Table} {s : Sparse.State} {c : CallId} {payload : Payload}
    {tag : Sparse.NumericTag} {loc : Location}
    (interp : Interprets table s) (atCall : get? table c = some payload)
    (ensures : Ensures payload tag loc) : ProtectedAt s c tag loc := by
  obtain ⟨locations, atTag, atByte⟩ := ensures
  exact (interp.entries atCall atTag atByte).2

theorem live_guard {s : Sparse.State} {c : CallId} {tag : Sparse.NumericTag} {loc : Location}
    (protectedAt : ProtectedAt s c tag loc) :
    ∃ tree writer, s.blocks loc.1 = some tree ∧
      tree.find? (fun item => item.info.tag == tag) = some writer ∧
      writer.info.protector = some ⟨c, .strong⟩ ∧
      protectorActive s.calls writer.info.protector = true ∧ Live writer loc.2 := by
  obtain ⟨tree, writer, atBlock, atTag, protector, enabled⟩ := protectedAt.item
  exact ⟨tree, writer, atBlock, atTag, protector,
    by simp [protector, protectorActive, protectedAt.live], enabled⟩

private theorem mapM_available {α β : Type} {f : α → Option β} {xs : List α}
    (ok : ∀ x ∈ xs, (f x).isSome = true) : (xs.mapM f).isSome = true := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx := ok x (.head _)
    have ht := ih (fun y member => ok y (.tail _ member))
    cases h : f x with
    | none => simp [h] at hx
    | some y =>
      cases hs : rest.mapM f with
      | none => simp [hs] at ht
      | some ys => simp [List.mapM_cons, h, hs]

private theorem writeAt_available {calls : List CallId} {item : Sparse.Item} {via : Tag} {off : Int}
    (localOK : (accessRelation item.info.path via).isLocal = true →
      (item.effective off).permission = .active ∨ (item.effective off).permission = .reserved false)
    (foreignOK : (accessRelation item.info.path via).isLocal = false →
      (item.effective off).init = .lazy ∨ protectorActive calls item.info.protector = false) :
    (writeAt calls via item off).isSome = true := by
  unfold writeAt
  by_cases localAccess : (accessRelation item.info.path via).isLocal = true
  · have hit : applyAccessPerm .write (accessRelation item.info.path via)
        (protectorActive calls item.info.protector) (item.effective off) =
        some ⟨.initialized, .active⟩ := by
      apply (applyAccessPerm_eq_some_iff ..).mpr
      refine ⟨?_, by simp [localAccess], ?_⟩
      · rcases localOK localAccess with active | reserved
        · simp [applyAccessPermInner, localAccess, active]
        · simp [applyAccessPermInner, localAccess, reserved]
      · intro _ _ different
        cases different
    simp [hit]
  · have foreign : (accessRelation item.info.path via).isLocal = false := Bool.eq_false_iff.mpr localAccess
    rw [Activation.foreign_write foreign]
    rcases foreignOK foreign with lazy | gone
    · simp [lazy]
    · simp [gone]

variable {program : Program} {s s' : Sparse.State} {loc : Location} {tag : Sparse.NumericTag}
variable {stored : Int} {tail : Source.Expr} {out : Thread}

theorem reserved_step {c : CallId} {old : Sparse.Scalar}
    (protectedAt : ProtectedAt s c tag loc) (control : ReservedControl s loc tag old)
    (clear : ForeignClear s loc tag) :
    ∃ next, Activation.Step program s
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail)
      (.inl (seq (.val [.poison]) tail)) next := by
  obtain ⟨tree, writer, atBlock, atTag, _, _, _⟩ := live_guard protectedAt
  obtain ⟨byte, prior, selected, atPrior, found, _, shape⟩ := control
  cases Option.some.inj (atBlock.symm.trans atPrior)
  cases Option.some.inj (atTag.symm.trans found)
  let place : Sparse.Place := ⟨loc, tag, 1⟩
  have offsets : place.offsets = [loc.2] := by simp [place, Sparse.Place.offsets]
  have available : (write tree s.calls place).isSome = true := by
    have dispatch : write tree s.calls place =
        tree.mapM (writeItem s.calls writer.info.path place.offsets) := by
      simp [write, place, atTag]
    rw [dispatch]
    apply mapM_available
    intro item member
    have effect : (writeAt s.calls writer.info.path item loc.2).isSome = true := by
      apply writeAt_available
      · intro localAccess
        have here := shape (item.project loc.2) (List.mem_map_of_mem member)
        unfold Sparse.Item.project at here
        cases related : accessRelation item.info.path writer.info.path with
        | self => exact .inr (congrArg LazyPermission.permission (by simpa only [related] using here))
        | descendant _ => exact .inl (congrArg LazyPermission.permission (by simpa only [related] using here))
        | ancestor _ | cousin => simp [related, Relation.isLocal] at localAccess
      · exact fun foreign => clear atBlock atTag member foreign
    simp [writeItem, offsets, effect]
  cases writing : write tree s.calls place with
  | none => simp [writing] at available
  | some nextTree =>
    have allocated : (s.heap loc).isSome = true := by simp [byte]
    exact ⟨_, Activation.literal_store_step_iff.mpr
      ⟨rfl, allocated, tree, nextTree, atBlock, writing, rfl⟩⟩

theorem clear_of_step
    (actual : Activation.Step program s
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail) out s') :
    ForeignClear s loc tag := by
  obtain ⟨_, _, before, _, atBlock, writing, _⟩ := Activation.literal_store_step_iff.mp actual
  intro tree writer other found atTag member foreign
  cases Option.some.inj (atBlock.symm.trans found)
  cases init : (other.effective loc.2).init with
  | lazy => exact .inl rfl
  | initialized =>
    cases guard : protectorActive s.calls other.info.protector with
    | false => exact .inr rfl
    | true =>
      rw [Activation.write_blocked atTag member foreign init guard] at writing
      contradiction

/-- The guard test reads only the selected block and the live call set. -/
theorem clear_transport {t : Sparse.State} (sameBlock : t.blocks loc.1 = s.blocks loc.1)
    (sameCalls : t.calls = s.calls) (clear : ForeignClear s loc tag) : ForeignClear t loc tag := by
  intro tree writer item atBlock atTag member foreign
  rw [sameCalls]
  exact clear (sameBlock.symm.trans atBlock) atTag member foreign

theorem reserved_reducible_iff {c : CallId} {old : Sparse.Scalar}
    (protectedAt : ProtectedAt s c tag loc) (control : ReservedControl s loc tag old) :
    Concurrent.Reducible (Activation.Step program) s
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail) ↔ ForeignClear s loc tag := by
  constructor
  · rintro ⟨_, _, actual⟩
    exact clear_of_step actual
  · intro clear
    obtain ⟨state, actual⟩ := reserved_step protectedAt control clear
    exact ⟨_, state, actual⟩

theorem source_clear_of_safe {initial current : Example18.Pool} {schedule : List Nat} {i : Nat}
    (safe : Concurrent.PoolSafe (Activation.Step program) initial)
    (reached : Concurrent.PoolSteps (Activation.Step program) initial schedule current)
    (found : current.threads[i]? =
      some (.inl (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail))) :
    ForeignClear current.state loc tag := by
  obtain ⟨_, _, actual⟩ := safe reached found
  exact clear_of_step actual

/-- A successful write through any tag keeps every interpreted strong
protector, including its exact call and its enabled initialized permission. -/
theorem protected_after_write {c : CallId} {other : Sparse.NumericTag} {watched : Location}
    (actual : Activation.Step program s
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail) out s')
    (protectedAt : ProtectedAt s c other watched) : ProtectedAt s' c other watched := by
  obtain ⟨_, _, before, after, atBlock, writing, rfl⟩ := Activation.literal_store_step_iff.mp actual
  obtain ⟨tree, writer, treeAt, atTag, protector, guard, enabled⟩ := live_guard protectedAt
  refine ⟨protectedAt.live, protectedAt.fresh, ?_⟩
  by_cases same : watched.1 = loc.1
  · rw [same, atBlock] at treeAt
    cases treeAt
    obtain ⟨via, mapped⟩ := write_map Nat.one_ne_zero writing
    obtain ⟨next, found, updated⟩ := find_after_write (fun step => (item_effect step).1) mapped atTag
    obtain ⟨info, disjoint, effect⟩ := item_effect updated
    refine ⟨after, next, by simp [replaceBlock, same], found, by simpa [← info] using protector, ?_⟩
    by_cases covered : watched.2 ∈ (⟨loc, tag, 1⟩ : Sparse.Place).offsets
    · have stepped := effect watched.2 covered
      unfold writeAt at stepped
      exact ((applyAccessPerm_eq_some_iff ..).mp stepped).2.2 guard
    · simpa only [Live, disjoint watched.2 covered] using enabled
  · exact ⟨tree, writer, by simpa [replaceBlock, same] using treeAt, atTag, protector, enabled⟩

theorem interp_after_write {table : Table}
    (actual : Activation.Step program s
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail) out s')
    (held : Interprets table s) : Interprets table s' := by
  have counters : s'.calls = s.calls ∧ s'.nextTag = s.nextTag := by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := Activation.literal_store_step_iff.mp actual
    exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_, @held.unique⟩
  · intro _ _ atCall
    simpa only [counters.1] using held.live atCall
  · intro _ _ _ _ atCall atTag
    simpa only [counters.2] using held.fresh atCall atTag
  · intro _ _ _ _ _ _ atCall atTag atByte
    obtain ⟨same, protects⟩ := held.entries atCall atTag atByte
    exact ⟨same, protected_after_write actual protects⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource
