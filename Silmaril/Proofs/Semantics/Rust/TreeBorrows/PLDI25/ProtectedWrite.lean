module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectedWrite.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.ProtectedWrite

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectedWrite

private theorem mapM_members {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (step : xs.mapM f = some ys) :
    (∀ x ∈ xs, ∃ y ∈ ys, f x = some y) ∧ (∀ y ∈ ys, ∃ x ∈ xs, f x = some y) := by
  induction xs generalizing ys with
  | nil => simp_all
  | cons x xs ih =>
    cases hx : f x with
    | none => simp [List.mapM_cons, hx] at step
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [List.mapM_cons, hx, hxs] at step
      | some tail =>
        have ⟨forward, backward⟩ := ih hxs
        simp [List.mapM_cons, hx, hxs] at step
        subst ys
        constructor
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact ⟨y, by simp, hx⟩
          · obtain ⟨b, hb, update⟩ := forward a ha
            exact ⟨b, List.mem_cons_of_mem _ hb, update⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact ⟨x, by simp, hx⟩
          · obtain ⟨a, ha, update⟩ := backward b hb
            exact ⟨a, List.mem_cons_of_mem _ ha, update⟩

private theorem eq_of_tag_eq {tree : Tree} (unique : (tree.map Node.tag).Nodup)
    {a b : Node} (ha : a ∈ tree) (hb : b ∈ tree) (same : a.tag = b.tag) : a = b := by
  induction tree with
  | nil => simp at ha
  | cons head tail ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at unique
    rcases List.mem_cons.mp ha with rfl | ha
    · rcases List.mem_cons.mp hb with rfl | hb
      · rfl
      · exact (unique.1 ⟨b, hb, same.symm⟩).elim
    · rcases List.mem_cons.mp hb with hb | hb
      · subst b
        exact (unique.1 ⟨a, ha, same⟩).elim
      · exact ih unique.2 ha hb

private theorem cousin_symm {a b : Tag} (h : accessRelation a b = .cousin) :
    accessRelation b a = .cousin := by
  unfold accessRelation at h
  split at h
  · contradiction
  · rename_i different
    split at h
    · contradiction
    · rename_i notPrefix
      split at h
      · contradiction
      · rename_i notReverse
        simp [accessRelation, Ne.symm different, notPrefix, notReverse]

private theorem nodeWrite_spec {node next : Node} {calls : List CallId} {via : Tag}
    (step : node.applyAccess calls via .write = some next) :
    next.tag = node.tag ∧ next.protector = node.protector ∧
      applyAccessPerm .write (accessRelation node.tag via)
        (protectorActive calls node.protector) node.perm = some next.perm := by
  unfold Node.applyAccess at step
  cases h : applyAccessPerm .write (accessRelation node.tag via)
      (protectorActive calls node.protector) node.perm <;> simp [h] at step
  subst next
  exact ⟨rfl, rfl, rfl⟩

private theorem literallyDisabled (calls : List CallId) (tree : Tree) (node : Node)
    (h : node.perm.permission = .disabled) : IsDisabled calls tree node.tag node.perm := by
  obtain ⟨tag, protector, init, perm⟩ := node
  change perm = .disabled at h
  subst perm
  cases init
  · exact .lazy .disabled
  · exact .initialized

private theorem local_active {r : Relation} {prot : Bool} (localAccess : r.isLocal = true)
    {p : LazyPermission} (step : applyAccessPerm .write r prot ⟨.initialized, .active⟩ = some p) :
    p = ⟨.initialized, .active⟩ := by
  simpa [applyAccessPerm, applyAccessPermInner, afterAccessInit, localAccess] using step.symm

private theorem perm_ext {p q : LazyPermission} (init : p.init = q.init)
    (permission : p.permission = q.permission) : p = q := by
  cases p
  cases q
  simp_all

private theorem foreign_write {r : Relation} {prot : Bool} {old next : LazyPermission}
    (foreignAccess : r.isLocal = false) (step : applyAccessPerm .write r prot old = some next) :
    next.init = old.init ∧
      next.permission = (if old.permission = .reservedIM ∧ prot = false then .reservedIM
        else .disabled) := by
  obtain ⟨inner, init, _⟩ := (applyAccessPerm_eq_some_iff .write r prot old next).mp step
  have initEq : next.init = old.init := by
    cases hn : next.init <;> cases ho : old.init <;> simp_all
  refine ⟨initEq, ?_⟩
  cases hp : old.permission <;> cases prot <;>
    simpa [applyAccessPermInner, foreignAccess, hp] using inner.symm

/-- `trees_equal_asymmetric_prot.v:tree_equal_asymmetric_write_protected`,
at one effective byte. The permission proof splits into the writer and its
ancestors, descendants blocked by an immediate child, and cousins. -/
theorem treeEqual_after_write {tree next : Tree} {calls : List CallId} {accessed : Node}
    (unique : (tree.map Node.tag).Nodup) (present : accessed ∈ tree)
    (activeProtector : protectorActive calls accessed.protector = true)
    (children : HasImmediateChildren (tree.map Node.tag) accessed.tag)
    (shape : WriteShape calls tree accessed.tag)
    (step : tree.applyAccess calls accessed.tag .write = some next)
    (direction : Direction) : TreeEqual calls direction tree next := by
  have mapped : tree.mapM (fun node => node.applyAccess calls accessed.tag .write) =
      some next := by
    unfold Tree.applyAccess at step
    split at step
    · exact step
    · contradiction
  have ⟨forward, backward⟩ := mapM_members mapped
  refine ⟨(Tree.applyAccess_preserves_metadata tree next calls accessed.tag .write step).symm, ?_⟩
  intro old oldMem new newMem same
  obtain ⟨pre, preMem, update⟩ := backward new newMem
  have updated := nodeWrite_spec update
  have : pre = old := eq_of_tag_eq unique preMem oldMem (updated.1.symm.trans same.symm)
  subst pre
  obtain ⟨_, sameProtector, updatePerm⟩ := updated
  refine ⟨sameProtector.symm, ?_⟩
  have nodeShape := shape old oldMem
  cases rel : accessRelation old.tag accessed.tag with
  | self | descendant _ =>
    have active : old.perm = ⟨.initialized, .active⟩ := by simpa [rel] using nodeShape
    rw [rel, active] at updatePerm
    rw [active, local_active rfl updatePerm]
    exact .refl _
  | ancestor immediate =>
    obtain ⟨childTag, childTagMem, childRel, childPrefix⟩ :=
      children old.tag (List.mem_map_of_mem oldMem) (by simp [rel, Relation.isFromAncestor])
    obtain ⟨child, childMem, rfl⟩ := List.mem_map.mp childTagMem
    have childDisabled : child.perm.permission = .disabled := by
      simpa [childRel] using shape child childMem
    obtain ⟨child', child'Mem, childStep⟩ := forward child childMem
    obtain ⟨child'Tag, _, childUpdate⟩ := nodeWrite_spec childStep
    rw [childRel] at childUpdate
    have child'Disabled : child'.perm.permission = .disabled := by
      simpa [childDisabled] using (foreign_write rfl childUpdate).2
    rw [rel] at updatePerm
    exact .disabledParent child.tag
      ⟨child, childMem, rfl, childPrefix, literallyDisabled calls tree child childDisabled⟩
      ⟨child', child'Mem, child'Tag, childPrefix, by
        simpa [child'Tag] using literallyDisabled calls next child' child'Disabled⟩
      (foreign_write rfl updatePerm).1.symm
  | cousin =>
    rw [rel] at updatePerm
    obtain ⟨init, perm⟩ := foreign_write rfl updatePerm
    rw [rel] at nodeShape
    change (match old.perm.permission with
      | .disabled => True
      | .reservedIM => protectorActive calls old.protector = false
      | _ => old.perm.init = .lazy) at nodeShape
    cases oldPerm : old.perm.permission with
    | disabled =>
      have newPerm : new.perm.permission = .disabled := by simpa [oldPerm] using perm
      have eq : old.perm = new.perm := perm_ext init.symm (oldPerm.trans newPerm.symm)
      rw [eq]
      exact .refl _
    | reservedIM =>
      have unprotected : protectorActive calls old.protector = false := by
        simpa [oldPerm] using nodeShape
      have newPerm : new.perm.permission = .reservedIM := by
        simpa [oldPerm, unprotected] using perm
      have eq : old.perm = new.perm := perm_ext init.symm (oldPerm.trans newPerm.symm)
      rw [eq]
      exact .refl _
    | reserved _ | frozen | active =>
      have lazy : old.perm.init = .lazy := by simpa [oldPerm] using nodeShape
      have newDisabled : new.perm.permission = .disabled := by simpa [oldPerm] using perm
      have notIM : old.perm.permission ≠ .reservedIM := by simp [oldPerm]
      have viaActive : accessed.perm = ⟨.initialized, .active⟩ := by
        simpa [accessRelation] using shape accessed present
      have oldEq : old.perm = ⟨.lazy, old.perm.permission⟩ := perm_ext lazy rfl
      have newEq : new.perm = ⟨.lazy, .disabled⟩ :=
        perm_ext (init.trans lazy) newDisabled
      conv => lhs; rw [oldEq]
      rw [newEq]
      exact .pseudoDisabled (.cousin accessed _ present (cousin_symm rel) activeProtector viaActive notIM)
        .disabled

private theorem treeEqual_refl {calls : List CallId} {direction : Direction} {tree : Tree}
    (unique : (tree.map Node.tag).Nodup) : TreeEqual calls direction tree tree := by
  refine ⟨rfl, ?_⟩
  intro a ha b hb same
  rw [eq_of_tag_eq unique ha hb same]
  exact ⟨rfl, .refl _⟩

private theorem permEq_flip {calls : List CallId} {left right : Tree} {tag : Tag}
    {protector : Option Protector} {direction : Direction} {p q : LazyPermission}
    (eq : PermEqUpTo calls left right tag protector direction p q) :
    PermEqUpTo calls right left tag protector direction.flip q p := by
  cases eq with
  | refl p => exact .refl p
  | pseudo init active p q => exact .pseudo init active q p
  | postProtector init p q inactive => exact .postProtector init q p inactive
  | pseudoDisabled p q => exact .pseudoDisabled q p
  | disabledParent tag p q same => exact .disabledParent tag q p same.symm
  | frozenParent tag init p q witness =>
    exact .frozenParent tag init q p (by cases direction <;> exact witness)
  | directional init sim => exact .directional init (by cases direction <;> exact sim)

private theorem treeEqual_flip {calls : List CallId} {direction : Direction} {left right : Tree}
    (eq : TreeEqual calls direction left right) : TreeEqual calls direction.flip right left := by
  refine ⟨eq.metadata.symm, ?_⟩
  intro b hb a ha same
  obtain ⟨prot, perm⟩ := eq.permissions a ha b hb same.symm
  exact ⟨prot.symm, by simpa only [same, ← prot] using permEq_flip perm⟩

private theorem mapM_project {α β : Type} {f : α → Option α} (project : α → β)
    (g : β → Option β) {xs ys : List α} (step : xs.mapM f = some ys)
    (commutes : ∀ a b, f a = some b → g (project a) = some (project b)) :
    (xs.map project).mapM g = some (ys.map project) := by
  induction xs generalizing ys with
  | nil => simp_all
  | cons a tail ih =>
    cases first : f a with
    | none => simp [List.mapM_cons, first] at step
    | some b =>
      cases rest : tail.mapM f with
      | none => simp [List.mapM_cons, first, rest] at step
      | some next =>
        simp [List.mapM_cons, first, rest] at step
        subst ys
        simp [List.mapM_cons, commutes a b first, ih rest]

private theorem writeItem_project {calls : List CallId} {via : Tag} {offsets : List Int}
    {old new : Sparse.Item} (step : writeItem calls via offsets old = some new) (off : Int) :
    (if off ∈ offsets then (old.project off).applyAccess calls via .write
      else some (old.project off)) = some (new.project off) := by
  unfold writeItem at step
  split at step
  · rename_i all
    cases step
    by_cases covered : off ∈ offsets
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp all off covered)
      simp only [writeAt, Sparse.Item.effective] at hp
      simp [covered, Sparse.Item.project, Sparse.Item.effective, Node.applyAccess, writeAt, hp]
    · simp [covered, Sparse.Item.project, Sparse.Item.effective]
  · contradiction

theorem sparseTreeEqual_after_write {tree next : Sparse.Tree} {calls : List CallId}
    {place : Sparse.Place} {accessed : Sparse.Item}
    (positive : place.size ≠ 0)
    (found : tree.find? (fun item => item.info.tag == place.tag) = some accessed)
    (unique : (tree.map (fun item => item.info.tag)).Nodup)
    (activeProtector : protectorActive calls accessed.info.protector = true)
    (children : HasImmediateChildren (tree.map (fun item => item.info.path)) accessed.info.path)
    (shape : ∀ off ∈ place.offsets,
      WriteShape calls (tree.map (Sparse.Item.project off)) accessed.info.path)
    (step : write tree calls place = some next) (direction : Direction) :
    SparseTreeEqual calls direction tree next := by
  have mapped : tree.mapM (writeItem calls accessed.info.path place.offsets) = some next := by
    simpa [write, positive, found] using step
  intro off
  let project := Sparse.Item.project off
  have paths : (tree.map project).map Node.tag = tree.map (fun item => item.info.path) := by
    simp [List.map_map, Function.comp_def, project, Sparse.Item.project]
  have uniquePaths : (tree.map (fun item => item.info.path)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (List.pairwise_map.mp unique).imp (fun different same =>
      different (by simpa [Sparse.ItemInfo.path] using congrArg List.getLast? same))
  have projected := mapM_project project
    (fun n => if off ∈ place.offsets then n.applyAccess calls accessed.info.path .write else some n)
    mapped (fun _ _ h => writeItem_project h off)
  by_cases covered : off ∈ place.offsets
  · have present : project accessed ∈ tree.map project :=
      List.mem_map_of_mem (List.mem_of_find?_eq_some found)
    have contains : Tree.containsTag (tree.map project) accessed.info.path = true :=
      by
        apply List.any_eq_true.mpr
        exact ⟨project accessed, present, by simp [project, Sparse.Item.project]⟩
    have access : Tree.applyAccess (tree.map project) calls accessed.info.path .write =
        some (next.map project) := by
      simpa [Tree.applyAccess, contains, covered] using projected
    exact treeEqual_after_write (paths ▸ uniquePaths) present activeProtector (paths ▸ children)
      (shape off covered) access direction
  · simp only [ite_eq_right covered] at projected
    change (tree.map project).mapM (fun n => pure (f := Option) (id n)) = _ at projected
    rw [List.mapM_pure] at projected
    have same : tree.map project = next.map project := by simpa only
      [List.map_id, Option.pure_def, Option.some.injEq] using projected
    rw [← same]
    exact treeEqual_refl (paths ▸ uniquePaths)

theorem sparseTreeEqual_after_source_write {tree next : Sparse.Tree} {calls : List CallId}
    {place : Sparse.Place} {accessed : Sparse.Item}
    (positive : place.size ≠ 0)
    (found : tree.find? (fun item => item.info.tag == place.tag) = some accessed)
    (unique : (tree.map (fun item => item.info.tag)).Nodup)
    (activeProtector : protectorActive calls accessed.info.protector = true)
    (children : HasImmediateChildren (tree.map (fun item => item.info.path)) accessed.info.path)
    (shape : ∀ off ∈ place.offsets,
      WriteShape calls (tree.map (Sparse.Item.project off)) accessed.info.path)
    (step : write tree calls place = some next) : SparseTreeEqual calls .forwards next tree :=
  fun off => treeEqual_flip
    (sparseTreeEqual_after_write positive found unique activeProtector children shape step .backwards off)

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.ProtectedWrite
