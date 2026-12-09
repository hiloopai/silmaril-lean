module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Control

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program overwrite seq)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView (Kind)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed
open ProtectedWrite (WriteShape write writeItem writeAt)

theorem find_after_write {f : Sparse.Item → Option Sparse.Item} {old new : Sparse.Tree}
    {tag : Sparse.NumericTag} {item : Sparse.Item}
    (info : ∀ {x y}, f x = some y → x.info = y.info)
    (mapped : old.mapM f = some new)
    (found : old.find? (fun it => it.info.tag == tag) = some item) :
    ∃ next, new.find? (fun it => it.info.tag == tag) = some next ∧ f item = some next := by
  induction old generalizing new with
  | nil => simp at found
  | cons x xs ih =>
    cases head : f x with
    | none => simp [List.mapM_cons, head] at mapped
    | some y =>
      cases tail : xs.mapM f with
      | none => simp [List.mapM_cons, head, tail] at mapped
      | some ys =>
        simp [List.mapM_cons, head, tail] at mapped
        subst new
        have same := info head
        by_cases take : x.info.tag == tag
        · simp [take] at found
          subst item
          exact ⟨y, by simp [← same, take], head⟩
        · simp [take] at found
          obtain ⟨next, picked, effect⟩ := ih tail found
          exact ⟨next, by simpa [← same, take] using picked, effect⟩

private theorem write_active_of_local {rel : Relation} {guard : Bool}
    {before after : LazyPermission}
    (localAccess : rel.isLocal = true) (active : before = ⟨.initialized, .active⟩)
    (step : applyAccessPerm .write rel guard before = some after) :
    after = ⟨.initialized, .active⟩ := by
  have evaluated : applyAccessPerm .write rel guard before = some ⟨.initialized, .active⟩ := by
    cases guard <;> simp [applyAccessPerm, applyAccessPermInner, afterAccessInit, localAccess, active]
  exact Option.some.inj (step.symm.trans evaluated)

private def pointwiseShape (relation : Relation) (guard : Bool) (p : LazyPermission) : Prop :=
  match relation with
  | .self | .descendant _ => p = ⟨.initialized, .active⟩
  | .ancestor true => p.permission = .disabled
  | .ancestor false => True
  | .cousin => match p.permission with
    | .disabled => True
    | .reservedIM => guard = false
    | _ => p.init = .lazy

private theorem cousin_after_write {guard : Bool} {before after : LazyPermission}
    (step : applyAccessPerm .write .cousin guard before = some after) :
    pointwiseShape .cousin guard after := by
  have perm := ((applyAccessPerm_eq_some_iff ..).mp step).1
  cases p : before.permission with
  | reservedIM =>
    cases guard with
    | false =>
      have h : after.permission = .reservedIM := by
        simpa [applyAccessPermInner, Relation.isLocal, p] using perm.symm
      simp [pointwiseShape, h]
    | true =>
      have h : after.permission = .disabled := by
        simpa [applyAccessPermInner, Relation.isLocal, p] using perm.symm
      simp [pointwiseShape, h]
  | reserved _ | active | frozen | disabled =>
    have h : after.permission = .disabled := by
      simpa [applyAccessPermInner, Relation.isLocal, p] using perm.symm
    simp [pointwiseShape, h]

private theorem ancestor_after_write {immediate guard : Bool} {before after : LazyPermission}
    (step : applyAccessPerm .write (.ancestor immediate) guard before = some after)
    (disabled : immediate = true → before.permission = .disabled) :
    pointwiseShape (.ancestor immediate) guard after := by
  cases immediate
  · trivial
  · have perm := ((applyAccessPerm_eq_some_iff ..).mp step).1
    change after.permission = .disabled
    simpa [applyAccessPermInner, Relation.isLocal, disabled rfl] using perm.symm

private theorem write_keeps_shape {relation : Relation} {guard : Bool}
    {before after : LazyPermission}
    (step : applyAccessPerm .write relation guard before = some after)
    (shape : pointwiseShape relation guard before) :
    pointwiseShape relation guard after := by
  cases relation with
  | self => exact write_active_of_local rfl shape step
  | descendant _ => exact write_active_of_local rfl shape step
  | ancestor immediate => exact ancestor_after_write step (fun h => by subst immediate; exact shape)
  | cousin => exact cousin_after_write step

private def reservedPermission (relation : Relation) (p : LazyPermission) : Prop :=
  match relation with
  | .self => p = ⟨.initialized, .reserved false⟩
  | .descendant _ => p = ⟨.initialized, .active⟩
  | .ancestor true => p.permission = .disabled
  | .ancestor false => True
  | .cousin => p.init = .lazy ∨ p.permission ≠ .active

private theorem write_promotes_shape {relation : Relation} {guard : Bool}
    {before after : LazyPermission}
    (step : applyAccessPerm .write relation guard before = some after)
    (shape : reservedPermission relation before) :
    pointwiseShape relation guard after := by
  cases relation with
  | self =>
    change before = ⟨.initialized, .reserved false⟩ at shape
    have evaluated : applyAccessPerm .write .self guard before = some ⟨.initialized, .active⟩ := by
      cases guard <;> simp [applyAccessPerm, applyAccessPermInner, afterAccessInit, Relation.isLocal, shape]
    exact Option.some.inj (step.symm.trans evaluated)
  | descendant _ => exact write_active_of_local rfl shape step
  | ancestor immediate => exact ancestor_after_write step (fun h => by subst immediate; exact shape)
  | cousin => exact cousin_after_write step

private theorem write_establishes_shape {old new : Sparse.Tree} {calls : List CallId}
    {loc : Location} {tag : Sparse.NumericTag} {writer : Sparse.Item}
    (found : old.find? (fun it => it.info.tag == tag) = some writer)
    (effect : ∀ prior ∈ old, ∀ value,
      writeAt calls writer.info.path prior loc.2 = some value →
      pointwiseShape (accessRelation prior.info.path writer.info.path)
        (protectorActive calls prior.info.protector) value)
    (written : write old calls ⟨loc, tag, 1⟩ = some new) :
    ∃ next, new.find? (fun it => it.info.tag == tag) = some next ∧
      next.info = writer.info ∧ WriteShape calls (new.map (Sparse.Item.project loc.2)) next.info.path := by
  have mapped : old.mapM (writeItem calls writer.info.path (⟨loc, tag, 1⟩ : Sparse.Place).offsets) =
      some new := by simpa [write, found] using written
  obtain ⟨next, picked, writing⟩ := find_after_write (fun h => (item_effect h).1) mapped found
  have nextInfo := (item_effect writing).1
  refine ⟨next, picked, nextInfo.symm, ?_⟩
  intro node mem
  obtain ⟨item, member, rfl⟩ := List.mem_map.mp mem
  obtain ⟨prior, oldMember, update⟩ := write_member mapped item member
  obtain ⟨info, _, itemWrite⟩ := item_effect update
  have covered : loc.2 ∈ (⟨loc, tag, 1⟩ : Sparse.Place).offsets := by simp [Sparse.Place.offsets]
  have preserved := effect prior oldMember _ (itemWrite loc.2 covered)
  simp only [Sparse.Item.project, ← nextInfo, ← info]
  cases related : accessRelation prior.info.path writer.info.path with
  | ancestor immediate =>
    cases immediate
    · trivial
    · simpa only [pointwiseShape, related] using preserved
  | self | descendant _ =>
    simpa only [pointwiseShape, related] using preserved
  | cousin =>
    cases status : (item.effective loc.2).permission with
    | disabled => trivial
    | reserved _ | reservedIM | active | frozen =>
      simpa only [pointwiseShape, related, status] using preserved

variable {program : Program} {s s' : Sparse.State} {loc : Location}
variable {tag : Sparse.NumericTag} {stored : Int} {tail : Source.Expr} {out : Thread}
variable {old : Sparse.Scalar}

theorem active_after_store
    (actual : Activation.Step program s (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail) out s')
    (control : ActiveControl s loc tag old) : ActiveControl s' loc tag (.integer stored) := by
  obtain ⟨_, _, before, after, atBlock, written, rfl⟩ := Activation.literal_store_step_iff.mp actual
  obtain ⟨_, tree, writer, block, found, live, shape⟩ := control
  rw [atBlock] at block
  cases block
  obtain ⟨next, picked, same, shape'⟩ := write_establishes_shape found
    (fun previous member _ step => write_keeps_shape step
      (shape (previous.project loc.2) (List.mem_map_of_mem member))) written
  exact ⟨by simp [overwrite], after, next, by simp [replaceBlock], picked, by simpa [same, overwrite] using live, shape'⟩

theorem reserved_after_store
    (actual : Activation.Step program s (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail) out s')
    (control : ReservedControl s loc tag old) : ActiveControl s' loc tag (.integer stored) := by
  obtain ⟨_, _, before, after, atBlock, written, rfl⟩ := Activation.literal_store_step_iff.mp actual
  obtain ⟨_, tree, writer, block, found, live, shape⟩ := control
  rw [atBlock] at block
  cases block
  obtain ⟨next, picked, same, shape'⟩ := write_establishes_shape found
    (fun previous member _ step => write_promotes_shape step
      (shape (previous.project loc.2) (List.mem_map_of_mem member))) written
  exact ⟨by simp [overwrite], after, next, by simp [replaceBlock], picked,
    by simpa [same, overwrite] using live, shape'⟩

theorem local_after_store
    (actual : Activation.Step program s (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail) out s')
    (control : LocalRootControl s loc tag old) : LocalRootControl s' loc tag (.integer stored) := by
  obtain ⟨_, _, before, after, atBlock, written, rfl⟩ := Activation.literal_store_step_iff.mp actual
  obtain ⟨_, writer, block, numeric, unprotected, active⟩ := control
  rw [atBlock] at block
  cases block
  have found : [writer].find? (fun it => it.info.tag == tag) = some writer := by simp [numeric]
  have mapped : [writer].mapM (writeItem s.calls writer.info.path (⟨loc, tag, 1⟩ : Sparse.Place).offsets) =
      some after := by simpa [write, found] using written
  cases itemStep : writeItem s.calls writer.info.path (⟨loc, tag, 1⟩ : Sparse.Place).offsets writer with
  | none => simp [List.mapM_cons, itemStep] at mapped
  | some next =>
    simp [List.mapM_cons, itemStep] at mapped
    subst after
    obtain ⟨same, _, effect⟩ := item_effect itemStep
    have atOffset := effect loc.2 (by simp [Sparse.Place.offsets])
    have samePath : (accessRelation writer.info.path writer.info.path).isLocal = true := by
      simp [accessRelation, Relation.isLocal]
    refine ⟨by simp [overwrite], next, by simp [replaceBlock], ?_, ?_,
      write_active_of_local samePath active atOffset⟩
    · simpa [← same] using numeric
    · simpa [← same] using unprotected

theorem other_control {watched : Location} {other : Sparse.NumericTag} {kind : Kind}
    (actual : Activation.Step program s (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail) out s')
    (apart : watched.1 ≠ loc.1) (held : Control kind s watched other old) :
    Control kind s' watched other old := by
  cases kind with
  | publicTag => exact public_after_store actual held
  | localTag | active | reserved =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := Activation.literal_store_step_iff.mp actual
    have different : watched ≠ loc := fun h => apart (congrArg Prod.fst h)
    simpa [Control, LocalRootControl, ActiveControl, ReservedControl, overwrite, replaceBlock, apart, different] using held

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed
