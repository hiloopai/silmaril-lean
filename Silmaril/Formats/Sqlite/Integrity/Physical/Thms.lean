module
public import Silmaril.Formats.Sqlite.Integrity.Physical.Defs
public import Mathlib.Data.List.Chain
import Silmaril.Proofs.Formats.Sqlite.Integrity.Physical

/-! Each physical algorithm decides exactly its declarative statement. -/
public section
namespace Silmaril.Formats.Sqlite.Integrity

theorem adjacentOk_iff {α : Type} (r : α → α → Bool) (l : List α) :
    adjacentOk r l = true ↔ l.IsChain (fun a b => r a b = true) :=
  Proofs.Formats.Sqlite.Integrity.adjacentOk_iff r l

/-- The enumerated header fields are exactly those denoting a power of two
from 512 to 65536, with 65536 written as 1. -/
theorem legalPageSizeField_iff (field : Nat) :
    legalPageSizeField field = true ↔ field < 65536 ∧ LegalPageSize (pageSizeOfField field) :=
  Proofs.Formats.Sqlite.Integrity.legalPageSizeField_iff field

theorem Header.geometryOk_iff (header : Header) (fileLength : Nat) :
    header.geometryOk fileLength = true ↔ header.GeometryValid fileLength :=
  Proofs.Formats.Sqlite.Integrity.geometryOk_iff header fileLength

/-- Sorting by offset and comparing neighbours decides pairwise disjointness
of nonempty cells. -/
theorem cellsDisjointOk_iff (cells : List Cell) (sized : ∀ cell ∈ cells, 0 < cell.size) :
    cellsDisjointOk cells = true ↔ cells.Pairwise Cell.Disjoint :=
  Proofs.Formats.Sqlite.Integrity.cellsDisjointOk_iff cells sized

theorem Leaf.layoutOk_iff (usable number : Nat) (leaf : Leaf) :
    leaf.layoutOk usable number = true ↔ leaf.Layout usable number :=
  Proofs.Formats.Sqlite.Integrity.layoutOk_iff usable number leaf

theorem pageOk_iff (policy : Policy) (header : Header) (number : Nat) (page : Page) :
    pageOk policy header number page = true ↔ PageValid policy header number page :=
  Proofs.Formats.Sqlite.Integrity.pageOk_iff policy header number page

theorem ownershipOk_iff (pageCount : Nat) (roots : List Nat) :
    ownershipOk pageCount roots = true ↔ Ownership pageCount roots :=
  Proofs.Formats.Sqlite.Integrity.ownershipOk_iff pageCount roots

end Silmaril.Formats.Sqlite.Integrity
