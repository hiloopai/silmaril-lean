module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Access

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25

/-- An access is local exactly at the accessed node and its ancestors. -/
theorem accessRelation_isLocal_iff (node via : Tag) :
    (accessRelation node via).isLocal = true ↔ node <+: via :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.accessRelation_isLocal_iff node via

/-- An access comes from a strict ancestor exactly when the accessed tag is a proper prefix. -/
theorem accessRelation_isFromAncestor_iff (node via : Tag) :
    (accessRelation node via).isFromAncestor = true ↔ via <+: node ∧ node ≠ via :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.accessRelation_isFromAncestor_iff node via

/-- The permission table rejects local accesses on Disabled, and local writes on Frozen
or actively protected conflicted Reserved. -/
theorem applyAccessPermInner_eq_none_iff (kind : Access) (rel : Relation) (isProtected : Bool)
    (p : Permission) :
    applyAccessPermInner kind rel isProtected p = none ↔
      rel.isLocal = true ∧
        (p = .disabled ∨ kind = .write ∧
          (p = .frozen ∨ p = .reserved true ∧ isProtected = true)) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.applyAccessPermInner_eq_none_iff kind rel isProtected p

/-- A successful access has the permission computed by the inner table and the stated
initialization status, and obeys the active-protector guard. -/
theorem applyAccessPerm_eq_some_iff (kind : Access) (rel : Relation) (isProtected : Bool)
    (old next : LazyPermission) :
    applyAccessPerm kind rel isProtected old = some next ↔
      applyAccessPermInner kind rel isProtected old.permission = some next.permission ∧
      (next.init = .initialized ↔ old.init = .initialized ∨ rel.isLocal = true) ∧
      (isProtected = true → next.init = .initialized → next.permission ≠ .disabled) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.applyAccessPerm_eq_some_iff kind rel isProtected old next

/-- UB is either rejection by the inner table or a Disabled result at an initialized,
actively protected permission. This includes an already Disabled permission. -/
theorem applyAccessPerm_eq_none_iff (kind : Access) (rel : Relation) (isProtected : Bool)
    (old : LazyPermission) :
    applyAccessPerm kind rel isProtected old = none ↔
      applyAccessPermInner kind rel isProtected old.permission = none ∨
      (isProtected = true ∧ (old.init = .initialized ∨ rel.isLocal = true) ∧
        applyAccessPermInner kind rel isProtected old.permission = some .disabled) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.applyAccessPerm_eq_none_iff kind rel isProtected old

/-- A successful read or write maintains the archive invariant that Active implies initialized. -/
theorem applyAccessPerm_preserves_wellFormed (kind : Access) (rel : Relation)
    (isProtected : Bool) (old next : LazyPermission)
    (wf : old.WellFormed) (step : applyAccessPerm kind rel isProtected old = some next) :
    next.WellFormed :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.applyAccessPerm_preserves_wellFormed kind rel isProtected old next wf step

/-- The two orders of any pair of reads yield the same permission and initialization
status, or both fail. Corresponds to `apply_access_perm_read_commutes` in
`read_read_reorder/low_level.v`. -/
theorem applyAccessPerm_read_commutes (a b : Relation) (isProtected : Bool) (old : LazyPermission) :
    (applyAccessPerm .read a isProtected old).bind (applyAccessPerm .read b isProtected) =
    (applyAccessPerm .read b isProtected old).bind (applyAccessPerm .read a isProtected) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.applyAccessPerm_read_commutes a b isProtected old

/-- From a well-formed permission, two individually successful reads can be composed.
Corresponds to `apply_access_perm_read_persistent` in `read_read_reorder/low_level.v`. -/
theorem applyAccessPerm_read_persistent (a b : Relation) (isProtected : Bool)
    (old first second : LazyPermission) (wf : old.WellFormed)
    (readA : applyAccessPerm .read a isProtected old = some first)
    (readB : applyAccessPerm .read b isProtected old = some second) :
    (applyAccessPerm .read b isProtected first).isSome = true :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.applyAccessPerm_read_persistent a b isProtected old first second wf readA readB

/-- A successful read preserves whether a second read fails at a well-formed permission. -/
theorem applyAccessPerm_read_failure_iff (a b : Relation) (isProtected : Bool)
    (old first : LazyPermission) (wf : old.WellFormed)
    (readA : applyAccessPerm .read a isProtected old = some first) :
    applyAccessPerm .read b isProtected first = none ↔
      applyAccessPerm .read b isProtected old = none :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.applyAccessPerm_read_failure_iff a b isProtected old first wf readA

/-- An access preserves the ordered tags and protector metadata of all nodes. -/
theorem Tree.applyAccess_preserves_metadata (tree next : Tree) (calls : List CallId) (via : Tag)
    (kind : Access) (step : tree.applyAccess calls via kind = some next) :
    next.map (fun node => (node.tag, node.protector)) =
      tree.map (fun node => (node.tag, node.protector)) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Tree.applyAccess_preserves_metadata tree next calls via kind step

/-- Two reads through arbitrary tags either yield the same one-byte tree in both orders
or both fail. This is the single-byte permission-tree counterpart of
`tree_apply_access_commutes` in `read_read_reorder/low_level.v`. -/
theorem Tree.read_commutes (tree : Tree) (calls : List CallId) (a b : Tag) :
    (tree.applyAccess calls a .read).bind (fun next => next.applyAccess calls b .read) =
    (tree.applyAccess calls b .read).bind (fun next => next.applyAccess calls a .read) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Tree.read_commutes tree calls a b

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25
