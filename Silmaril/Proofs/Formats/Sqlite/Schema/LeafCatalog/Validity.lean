module

public import Silmaril.Formats.Sqlite.Schema.LeafCatalog.Defs

public section

namespace Silmaril.Proofs.Sqlite.Schema.LeafCatalog

open Silmaril.Formats.Sqlite.Schema.LeafCatalog
open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.Resolved

theorem tableWF (b : Binding) : b.table.WF where
  names := b.names
  types := fun _ => trivial
  supplied := ⟨⟨0, b.positive⟩, rfl⟩
  ranked := ⟨fun _ => 0, fun _ => .supplied none⟩
  layout := by
    cases ha : b.alias? with
    | none => simpa [Binding.table, ha] using Layout.Valid.hidden (t := b.table)
    | some i =>
      have hi : (b.table.column i).type.canAliasRowId = true := by
        change (DeclaredColumnType.strict (b.cols.get i).type : DeclaredColumnType Affinity _).canAliasRowId = true
        rw [b.integer i ha]; rfl
      simpa [Binding.table, ha] using Layout.Valid.alias (t := b.table) i .ordinary rfl hi

theorem tableEntries (b : Binding) :
    b.table.entries = [⟨.table .table, b.row.name, b.row.name⟩] := by
  cases ha : b.alias? <;> simp [Table.entries, Table.indexes, Layout.tree, Binding.table, ha]

theorem entries (bs : List Binding) :
    (assemble bs).relations.entries = bs.map (fun b => ⟨.table .table, b.row.name, b.row.name⟩) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simpa [assemble, Relations.entries, tableEntries] using ih

theorem wellFormed {source} (a : Admission source) : a.schema.WF where
  tables := by
    intro x hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    exact tableWF b
  roles := by
    intro x hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    exact b.ordinary
  createdNames := by
    intro x hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    exact fun _ h => (List.not_mem_nil h).elim
  views := by simp [Admission.schema, assemble]
  virtuals := by simp [Admission.schema, assemble]
  triggerNames := fun _ h => (List.not_mem_nil h).elim
  names := by simpa [Admission.schema, entries, Function.comp_def] using a.names
  triggers := by simp [Admission.schema, assemble]

theorem supported (b : Binding) : Projection.Supported b.table := by
  refine ⟨fun _ _ _ => rfl, ?_, rfl, fun _ => rfl⟩
  cases ha : b.alias? <;>
    simp [Projection.CollationsAgree, Table.primaryKey?, Binding.table, ha, Key.columns, Table.collation]

end Silmaril.Proofs.Sqlite.Schema.LeafCatalog
