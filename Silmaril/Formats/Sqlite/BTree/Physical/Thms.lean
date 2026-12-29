module

public import Silmaril.Formats.Sqlite.BTree.Physical.Defs
import Silmaril.Proofs.Formats.Sqlite.BTree.Physical.Structure

/-! # Physical B-tree correctness lemmas

Theorems about the decoded physical B-tree model. Short proofs stay inline;
longer proofs are in `Silmaril/Proofs/Formats/Sqlite/BTree/Physical/`.

## Uniform depth

`Uniform` trees have a well-defined height: the height parameter is unique.

## Reachability

The root page is always a member of the page set.

## Table tree key preservation

`toEntries` preserves the rowid keys of the leaf cells. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.BTree.Physical

/-! ## Uniform depth uniqueness -/

/-- A `Uniform h` table tree's height is determined by the tree. -/
theorem TableTree.Uniform.height_unique {h₁ h₂ : Nat} {tree : TableTree}
    (u₁ : tree.Uniform h₁) (u₂ : tree.Uniform h₂) : h₁ = h₂ :=
  _root_.Silmaril.Proofs.Formats.Sqlite.BTree.Physical.Structure.tableUniform_unique u₁ u₂

/-- A `Uniform h` index tree's height is determined by the tree. -/
theorem IndexTree.Uniform.height_unique {h₁ h₂ : Nat} {tree : IndexTree}
    (u₁ : tree.Uniform h₁) (u₂ : tree.Uniform h₂) : h₁ = h₂ :=
  _root_.Silmaril.Proofs.Formats.Sqlite.BTree.Physical.Structure.indexUniform_unique u₁ u₂

-- `#print axioms` barrier: the height-uniqueness proofs use only the
-- standard axioms.
-- #print axioms TableTree.Uniform.height_unique
-- #print axioms IndexTree.Uniform.height_unique

/-! ## Reachability -/

/-- The root page is always in the page set of a table tree. -/
theorem TableTree.root_mem_pages (tree : TableTree) :
    tree.pageNumber ∈ tree.pages := by
  cases tree <;> simp [TableTree.pageNumber, TableTree.pages, List.mem_cons]

/-- The root page is always in the page set of an index tree. -/
theorem IndexTree.root_mem_pages (tree : IndexTree) :
    tree.pageNumber ∈ tree.pages := by
  cases tree <;> simp [IndexTree.pageNumber, IndexTree.pages, List.mem_cons]

/-- The root page is always in the unified page set. -/
theorem PhysicalTree.root_mem_pages (tree : PhysicalTree) :
    tree.pageNumber ∈ tree.pages := by
  cases tree with
  | table t => exact TableTree.root_mem_pages t
  | index t => exact IndexTree.root_mem_pages t

/-! ## Table tree key preservation -/

/-- `toEntries` maps each leaf cell to its `(key, payload)` pair;
the first components are exactly the rowids. -/
theorem TableTree.toEntries_map_fst (tree : TableTree) :
    tree.toEntries.map Prod.fst = tree.rowids := by
  simp [TableTree.toEntries, TableTree.rowids, List.map_map]

end Silmaril.Formats.Sqlite.BTree.Physical
