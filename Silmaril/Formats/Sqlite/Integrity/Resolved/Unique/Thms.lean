module
public import Silmaril.Formats.Sqlite.Integrity.Resolved.Unique.Defs
public import Silmaril.Formats.Sqlite.Integrity.Resolved.Thms
import Silmaril.Proofs.Formats.Sqlite.Integrity.Resolved.Unique

public section
namespace Silmaril.Formats.Sqlite.Integrity.Resolved.Unique
open Silmaril.Formats.Sqlite.Schema

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {s : WholeImage.Snapshot file limits}
  {o : Option IndexMetadata.Observation}

/-- The complete first catalog row is the rendered table with its constraint. -/
theorem Binding.owner_source (b : Binding s o) :
    (s.forest.objects.head?.bind fun x => SchemaRow.ofRecord? x.1.record) = some b.decl.row :=
  Proofs.Formats.Sqlite.Integrity.Resolved.Unique.owner_source b

/-- Resolve the key from the owner alone, independently of the automatic
record, its entries, and any explicit-index observation. -/
theorem Binding.derived (b : Binding s o) :
    ((s.forest.objects.head?.bind fun x => SchemaRow.ofRecord? x.1.record).bind
      fun r => (parse? r).map Subtype.val) = some b.decl := by
  rw [b.owner_source]
  exact b.parsed

theorem Declaration.descriptor (d : Declaration) :
    d.table.uniqueKeys = [d.constraintIndex] ∧ d.constraintIndex.slot = 0 ∧
    d.expected = ⟨d.constraintIndex.name d.row.name, d.row.name,
      d.constraintIndex.key.positions.columns.map Fin.val, true⟩ := by
  refine ⟨rfl, rfl, ?_⟩
  simp [expected, constraintIndex, row, Silmaril.SQLite.Relational.Resolved.ColumnKey.positions,
    Silmaril.SQLite.Relational.Key.columns, Function.comp_def]

/-- Exactly one occurrence, preserving the original cell and full tree. -/
theorem Binding.sole_null (b : Binding s o) :
    (s.forest.objects.filter fun x => x.1.record[4]? == some .null) = [b.slots.auto] :=
  Proofs.Formats.Sqlite.Integrity.Resolved.Unique.sole_null b

theorem Binding.catalog (b : Binding s o) :
    b.observation.catalog = b.slots.auto.1.record ∧
    b.slots.auto.1.record = [.text "index", .text b.automatic.1.name, .text b.decl.row.name,
      .integer b.root, .null] :=
  ⟨b.original.symm, b.original⟩

theorem Binding.attached (b : Binding s o) :
    File.parse? file = some s.free.image ∧
    BTree.Wire.Tree.assembleImage s.free.image b.root.toInt.toNat limits = .ok b.automatic.2 ∧
    b.automatic.2.treeClaim.root = b.root.toInt.toNat ∧ b.automatic.2.treeClaim ∈ s.claims.trees :=
  Proofs.Formats.Sqlite.Integrity.Resolved.Unique.attached b

theorem Binding.unique_pair (b : Binding s o) {p : Option IndexMetadata.Observation} (c : Binding s p) :
    b.automatic = c.automatic :=
  Proofs.Formats.Sqlite.Integrity.Resolved.Unique.unique_pair b c

/-- If a consumer later decodes the keys, each one comes from the same
assembly and the descriptor and claim are preserved. No content test at bind time. -/
theorem Binding.projected (b : Binding s o) {data : Report.IndexData}
    (h : WholeImage.indexData? b.automatic.2 b.automatic.1 = some data) :
    data.spec = b.decl.expected ∧ data.claim = b.automatic.2.treeClaim ∧
    List.Forall₂ (fun e k => WholeImage.indexKey? b.decl.expected e = some k)
      b.automatic.2.entries data.entries :=
  Proofs.Formats.Sqlite.Integrity.Resolved.Unique.projected b h

theorem Companion.projection {d : Declaration} {x : Slot s} {obs : IndexMetadata.Observation}
    (c : Companion d (some x) (some obs)) :
    ∃ r b, SchemaRow.ofRecord? x.1.record = some r ∧ obs.catalog = x.1.record ∧
      Canonical r (b : IndexMetadata.Binding d.base.table obs) ∧
      x.2.assembly.root = r.rootPage ∧ c.explicit? = some (indexDef b, x.2.assembly) := by
  cases c with
  | present r b hr hc hs _ _ ht => exact ⟨r, b, hr, hc, hs, ht.2, rfl⟩

end Silmaril.Formats.Sqlite.Integrity.Resolved.Unique
