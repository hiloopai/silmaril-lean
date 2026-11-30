module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectedWrite.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.ProtectedWrite

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectedWrite

/-- One-byte instance of
`trees_equal/trees_equal_asymmetric_prot.v:tree_equal_asymmetric_write_protected`.
The writing tag exists, is protected by a live call, and satisfies the
pointwise conditions in `trees_equal_base.v`. The theorem assumes a successful
write and holds in either direction. -/
theorem treeEqual_after_write {tree next : Tree} {calls : List CallId} {accessed : Node}
    (unique : (tree.map Node.tag).Nodup) (present : accessed ∈ tree)
    (activeProtector : protectorActive calls accessed.protector = true)
    (children : HasImmediateChildren (tree.map Node.tag) accessed.tag)
    (shape : WriteShape calls tree accessed.tag)
    (step : tree.applyAccess calls accessed.tag .write = some next)
    (direction : Direction) : TreeEqual calls direction tree next :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.ProtectedWrite.treeEqual_after_write
    unique present activeProtector children shape step direction

/-- The range write preserves the relation on this allocation at every offset.
Covered sparse lookups project to the checked one-byte transition. Lookups
outside the range project to the original tree. -/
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
    SparseTreeEqual calls direction tree next :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.ProtectedWrite.sparseTreeEqual_after_write
    positive found unique activeProtector children shape step direction

/-- The new source tree goes on the left in the forward invariant.
`step_laws/steps_prot.v:source_write_protected_active` uses this orientation
before composing with the existing source-to-target relation. -/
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
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.ProtectedWrite.sparseTreeEqual_after_source_write
    positive found unique activeProtector children shape step

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectedWrite
