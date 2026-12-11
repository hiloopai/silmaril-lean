module

public import Silmaril.Formats.Sqlite.Schema.PrimaryRoles.Defs
public import Silmaril.Formats.Sqlite.Schema.PrimaryDeclaration.Thms
public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Thms
import Silmaril.Proofs.Formats.Sqlite.Schema.PrimaryRoles

public section
namespace Silmaril.Formats.Sqlite.Schema.PrimaryRoles

open Silmaril.SQLite.Relational.Resolved
open Integrity (SchemaRow)
open Integrity.WholeImage (Snapshot tableCells? rootOf?)
open BTree.Wire.Tree (assembleImage)

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {s : Snapshot file limits}
  {row : SchemaRow} {cols : InlinePrimary.Columns} {c : PrimaryDeclaration.Clause cols.length}
  {r : PrimaryDeclaration.Resolution s.free.image.header.schemaFormat row.name cols c}

theorem IndexAt.fields {i : Object s} {name raw} (h : IndexAt (s := s) row name i raw) :
    EntryKind.constraintIndex.fieldsFit (some i.2.assembly.root) none = true := by
  apply (PrimaryDeclaration.constraint_fields _ _).mpr
  rw [h.root.2]
  exact ⟨by have := h.root.1; omega, rfl⟩

private theorem owner_root {fmt} (h : PrimaryDeclaration.CatalogEvidence fmt row cols c) :
    1 < row.rootPage := by
  cases h with
  | inlineKey e => exact e.owner.2.2
  | tableKey e => exact e.owner.2.2

namespace Binding

variable (b : Binding s row r) (L : Language)

theorem owner_fields :
    (EntryKind.table r.layout.tree).fieldsFit (some b.owner.2.assembly.root) (some row.sql) = true := by
  simp [EntryKind.fieldsFit, EntryKind.tree?, b.root, owner_root b.source]

/-- Role order need not be catalog order. Preserve every remaining occurrence. -/
theorem partition : (b.objects ++ b.remaining).Perm s.forest.objects :=
  Proofs.Formats.Sqlite.Schema.PrimaryRoles.partition b

/-- Complete coverage by these roles alone requires an empty remainder. -/
theorem coverage_iff : b.objects.Perm s.forest.objects ↔ b.remaining = [] :=
  Proofs.Formats.Sqlite.Schema.PrimaryRoles.coverage b

theorem member {o : Object s} (h : o ∈ b.objects) : o ∈ s.forest.objects :=
  b.partition.subset (List.mem_append_left _ h)

/-- Decoded page-1 membership and assembly equations for each selected object. -/
theorem onImage {o : Object s} (h : o ∈ b.objects) :
    File.parse? file = some s.free.image ∧
    assembleImage s.free.image 1 limits = .ok s.forest.schema.assembly ∧
    tableCells? s.forest.schema.assembly = some (s.forest.objects.map Prod.fst) ∧
    o.1 ∈ s.forest.objects.map Prod.fst ∧ rootOf? o.1 = some o.2.assembly.root ∧
    assembleImage s.free.image o.2.assembly.root limits = .ok o.2.assembly :=
  ⟨s.parsed, by simpa only [s.forest.schemaRoot] using s.forest.schema.read,
   s.forest.complete, List.mem_map.mpr ⟨o, b.member h, rfl⟩, s.forest.roots o (b.member h), o.2.read⟩

/-- There is exactly one catalog object with the folded owner name. -/
theorem owner_iff {o : Object s} :
    o ∈ s.forest.objects ∧ named row.name o.1 = true ↔ o = b.owner :=
  Proofs.Formats.Sqlite.Schema.PrimaryRoles.owner_iff b

/-- Covers all non-owner candidates, independent of catalog position. -/
theorem candidate_iff {o : Object s} :
    (o ∈ s.forest.objects ∧ o ≠ b.owner) ∧ candidate row.name (slot r) o.1 = true ↔
      b.companion = some o := by
  rw [← Option.mem_toList, ← b.candidates, List.mem_filter,
    Proofs.Formats.Sqlite.Schema.PrimaryRoles.others_iff b]

theorem aliased (ht : c.tree = .table) (ha : r.AliasEligible) :
    (r.table L).entries = [⟨.table .table, row.name, row.name⟩] ∧
    b.owner.2.assembly.family = .table ∧ b.companion = none :=
  Proofs.Formats.Sqlite.Schema.PrimaryRoles.aliased b L ht ha

theorem clustered (ht : c.tree = .index) :
    (r.table L).entries = [⟨.table .index, row.name, row.name⟩] ∧
    b.owner.2.assembly.family = .index ∧ b.companion = none :=
  Proofs.Formats.Sqlite.Schema.PrimaryRoles.clustered b L ht

theorem indexed (ht : c.tree = .table) (ha : ¬ r.AliasEligible) :
    (r.table L).entries = [⟨.table .table, row.name, row.name⟩,
      ⟨.constraintIndex, slot r, row.name⟩] ∧
    b.owner.2.assembly.family = .table ∧
    ∃ i raw, b.companion = some i ∧ IndexAt (s := s) row (slot r) i raw :=
  Proofs.Formats.Sqlite.Schema.PrimaryRoles.indexed b L ht ha

/-- B-tree page claims of the two roles are disjoint by snapshot ownership. -/
theorem disjoint {i : Object s} (hi : b.companion = some i) {p : Nat}
    (hp : p ∈ b.owner.2.assembly.root :: b.owner.2.assembly.treeClaim.pages) :
    p ∉ i.2.assembly.root :: i.2.assembly.treeClaim.pages :=
  Proofs.Formats.Sqlite.Schema.PrimaryRoles.disjoint b hi hp

end Binding
end Silmaril.Formats.Sqlite.Schema.PrimaryRoles
