module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Defs

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25

theorem accessRelation_isLocal_iff (node via : Tag) :
    (accessRelation node via).isLocal = true ↔ node <+: via := by
  unfold accessRelation
  split
  · rename_i same
    subst via
    simp [Relation.isLocal]
  · split
    · rename_i hp
      simpa [Relation.isLocal] using (List.isPrefixOf_iff_prefix.mp hp)
    · rename_i notPrefix
      have h : ¬ node <+: via := fun pref => notPrefix (List.isPrefixOf_iff_prefix.mpr pref)
      split <;> simp [Relation.isLocal, h]

theorem accessRelation_isFromAncestor_iff (node via : Tag) :
    (accessRelation node via).isFromAncestor = true ↔ via <+: node ∧ node ≠ via := by
  unfold accessRelation
  split
  · simp_all [Relation.isFromAncestor]
  · rename_i different
    split
    · rename_i hp
      have h : ¬ via <+: node :=
        fun reverse => different ((List.isPrefixOf_iff_prefix.mp hp).eq_of_length_le reverse.length_le)
      simp [Relation.isFromAncestor, h]
    · split <;> simp_all [Relation.isFromAncestor]

theorem applyAccessPermInner_eq_none_iff (kind : Access) (rel : Relation) (isProtected : Bool)
    (p : Permission) :
    applyAccessPermInner kind rel isProtected p = none ↔
      rel.isLocal = true ∧
        (p = .disabled ∨ kind = .write ∧
          (p = .frozen ∨ p = .reserved true ∧ isProtected = true)) := by
  cases kind <;> cases rel <;> cases isProtected <;> cases p <;>
    simp [applyAccessPermInner, Relation.isLocal]
  all_goals rename_i conflicted; cases conflicted <;> simp

theorem applyAccessPerm_eq_some_iff (kind : Access) (rel : Relation) (isProtected : Bool)
    (old next : LazyPermission) :
    applyAccessPerm kind rel isProtected old = some next ↔
      applyAccessPermInner kind rel isProtected old.permission = some next.permission ∧
      (next.init = .initialized ↔ old.init = .initialized ∨ rel.isLocal = true) ∧
      (isProtected = true → next.init = .initialized → next.permission ≠ .disabled) := by
  rcases next with ⟨nextInit, nextPerm⟩
  unfold applyAccessPerm
  cases h : applyAccessPermInner kind rel isProtected old.permission with
  | none => simp
  | some p =>
    cases hrel : rel.isLocal <;> cases old.init <;> cases nextInit <;>
      cases isProtected <;> cases p <;> simp [afterAccessInit, hrel, LazyPermission.mk.injEq]
    all_goals rintro rfl <;> simp

theorem applyAccessPerm_eq_none_iff (kind : Access) (rel : Relation) (isProtected : Bool)
    (old : LazyPermission) :
    applyAccessPerm kind rel isProtected old = none ↔
      applyAccessPermInner kind rel isProtected old.permission = none ∨
      (isProtected = true ∧ (old.init = .initialized ∨ rel.isLocal = true) ∧
        applyAccessPermInner kind rel isProtected old.permission = some .disabled) := by
  unfold applyAccessPerm
  cases h : applyAccessPermInner kind rel isProtected old.permission with
  | none => simp
  | some p =>
    cases hrel : rel.isLocal <;> cases old.init <;> cases isProtected <;> cases p <;>
      simp [afterAccessInit, hrel]

theorem applyAccessPerm_preserves_wellFormed (kind : Access) (rel : Relation)
    (isProtected : Bool) (old next : LazyPermission)
    (wf : old.WellFormed) (step : applyAccessPerm kind rel isProtected old = some next) :
    next.WellFormed := by
  obtain ⟨inner, init, _⟩ := (applyAccessPerm_eq_some_iff kind rel isProtected old next).mp step
  intro active
  apply init.mpr
  rcases old with ⟨oldInit, oldPerm⟩
  cases kind <;> cases rel <;> cases oldPerm <;> cases isProtected <;>
    simp_all [applyAccessPermInner, Relation.isLocal, LazyPermission.WellFormed]
  all_goals rename_i conflicted; cases conflicted <;> simp_all

theorem applyAccessPerm_read_commutes (a b : Relation) (isProtected : Bool) (old : LazyPermission) :
    (applyAccessPerm .read a isProtected old).bind (applyAccessPerm .read b isProtected) =
    (applyAccessPerm .read b isProtected old).bind (applyAccessPerm .read a isProtected) := by
  rcases old with ⟨init, p⟩
  cases a <;> cases b <;> cases isProtected <;> cases init <;> cases p <;>
    simp [applyAccessPerm, applyAccessPermInner, afterAccessInit, Relation.isLocal]
  all_goals rename_i conflicted; cases conflicted <;>
    simp [applyAccessPerm, applyAccessPermInner, afterAccessInit, Relation.isLocal]

theorem applyAccessPerm_read_persistent (a b : Relation) (isProtected : Bool)
    (old first second : LazyPermission) (wf : old.WellFormed)
    (readA : applyAccessPerm .read a isProtected old = some first)
    (readB : applyAccessPerm .read b isProtected old = some second) :
    (applyAccessPerm .read b isProtected first).isSome = true := by
  rcases old with ⟨init, p⟩
  rcases p with (⟨_ | _⟩ | _ | _ | _ | _)
  all_goals cases a <;> cases b <;> cases isProtected <;> cases init <;>
    simp [LazyPermission.WellFormed] at wf <;>
    simp [applyAccessPerm, applyAccessPermInner, afterAccessInit, Relation.isLocal] at readA readB
  all_goals subst first
  all_goals simp [applyAccessPerm, applyAccessPermInner, afterAccessInit, Relation.isLocal]

theorem applyAccessPerm_read_failure_iff (a b : Relation) (isProtected : Bool)
    (old first : LazyPermission) (wf : old.WellFormed)
    (readA : applyAccessPerm .read a isProtected old = some first) :
    applyAccessPerm .read b isProtected first = none ↔
      applyAccessPerm .read b isProtected old = none := by
  constructor
  · intro fail
    cases readB : applyAccessPerm .read b isProtected old with
    | none => rfl
    | some second =>
      have h := applyAccessPerm_read_persistent a b isProtected old first second wf readA readB
      simp [fail] at h
  · intro fail
    simpa [readA, fail] using applyAccessPerm_read_commutes a b isProtected old

private theorem mapM_bind {α β γ : Type} (xs : List α) (f : α → Option β) (g : β → Option γ) :
    (xs.mapM f).bind (fun ys => ys.mapM g) = xs.mapM (fun x => (f x).bind g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons, ← ih]
    cases f x <;> cases xs.mapM f <;> simp [Option.bind, List.mapM_cons]
    rename_i y
    cases g y <;> rfl

private theorem node_read_commutes (node : Node) (calls : List CallId) (a b : Tag) :
    (node.applyAccess calls a .read).bind (fun n => n.applyAccess calls b .read) =
    (node.applyAccess calls b .read).bind (fun n => n.applyAccess calls a .read) := by
  rcases node with ⟨tag, protector, old⟩
  have expand (a b : Tag) :
      ((Node.mk tag protector old).applyAccess calls a .read).bind
          (fun n => n.applyAccess calls b .read) =
        ((applyAccessPerm .read (accessRelation tag a) (protectorActive calls protector) old).bind
          (applyAccessPerm .read (accessRelation tag b) (protectorActive calls protector))).map
          (Node.mk tag protector) := by
    unfold Node.applyAccess
    cases applyAccessPerm .read (accessRelation tag a) (protectorActive calls protector) old <;> simp
  rw [expand a b, expand b a]
  exact congrArg (·.map (Node.mk tag protector)) <|
    applyAccessPerm_read_commutes (accessRelation tag a) (accessRelation tag b)
      (protectorActive calls protector) old

private theorem mapM_preserves_map {α β : Type} (key : α → β)
    (update : α → Option α) (same : ∀ x x', update x = some x' → key x' = key x)
    (xs ys : List α) (step : xs.mapM update = some ys) : ys.map key = xs.map key := by
  induction xs generalizing ys with
  | nil => simp_all
  | cons x xs ih =>
    cases head : update x with
    | none => simp [List.mapM_cons, head] at step
    | some x' =>
      cases tail : xs.mapM update with
      | none => simp [List.mapM_cons, head, tail] at step
      | some xs' =>
        simp [List.mapM_cons, head, tail] at step
        subst ys
        simp [same x x' head, ih xs' tail]

theorem Tree.applyAccess_preserves_metadata (tree next : Tree) (calls : List CallId) (via : Tag)
    (kind : Access) (step : tree.applyAccess calls via kind = some next) :
    next.map (fun node => (node.tag, node.protector)) =
      tree.map (fun node => (node.tag, node.protector)) := by
  unfold Tree.applyAccess at step
  split at step
  · apply mapM_preserves_map _ _ _ _ _ step
    intro x x' h
    unfold Node.applyAccess at h
    cases hp : applyAccessPerm kind (accessRelation x.tag via)
      (protectorActive calls x.protector) x.perm <;> simp [hp] at h
    subst x'
    rfl
  · contradiction

private theorem containsTag_of_access (tree next : Tree) (calls : List CallId) (via tag : Tag)
    (step : tree.applyAccess calls via .read = some next) :
    next.containsTag tag = tree.containsTag tag := by
  have h := Tree.applyAccess_preserves_metadata tree next calls via .read step
  simpa only [List.any_map, Function.comp_def, Tree.containsTag] using
    congrArg (fun metadata => metadata.any (fun entry => entry.1 == tag)) h

private theorem tree_read_bind (tree : Tree) (calls : List CallId) (a b : Tag) :
    (tree.applyAccess calls a .read).bind (fun next => next.applyAccess calls b .read) =
      if tree.containsTag a && tree.containsTag b then
        tree.mapM (fun node => (node.applyAccess calls a .read).bind
          (fun n => n.applyAccess calls b .read))
      else none := by
  cases ha : tree.containsTag a with
  | false => simp [Tree.applyAccess, ha]
  | true =>
    cases first : tree.applyAccess calls a .read with
    | none =>
      have mapped := first
      simp [Tree.applyAccess, ha] at mapped
      simp [← mapM_bind, mapped]
    | some next =>
      have tags := containsTag_of_access tree next calls a b first
      have mapped := first
      simp [Tree.applyAccess, ha] at mapped
      simp [Tree.applyAccess, tags, ← mapM_bind, mapped]

theorem Tree.read_commutes (tree : Tree) (calls : List CallId) (a b : Tag) :
    (tree.applyAccess calls a .read).bind (fun next => next.applyAccess calls b .read) =
    (tree.applyAccess calls b .read).bind (fun next => next.applyAccess calls a .read) := by
  simp only [tree_read_bind, Bool.and_comm (tree.containsTag b), node_read_commutes _ _ b a]

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25
