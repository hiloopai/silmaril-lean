module

public import Silmaril.Formats.Sqlite.Schema.LeafCatalog.Defs
import Silmaril.Proofs.Formats.Sqlite.Schema.LeafCatalog.Validity

/-! Fidelity is relative to the existing packed-leaf parser and reader. -/

@[expose] public section

namespace Silmaril.Formats.Sqlite.Schema.LeafCatalog

open Silmaril.SQLite.Relational.Resolved

variable (b : Binding) {source : Bytes} (a : Admission source)

theorem inspect_source (bytes : Bytes) : (inspect bytes).source = bytes := rfl

theorem Admission.wellFormed : a.schema.WF :=
  Proofs.Sqlite.Schema.LeafCatalog.wellFormed a

/-- One table entry per decoded catalog row, in the same order. -/
theorem Admission.entries :
    a.schema.entries = (a.snapshot.tables.map Prod.fst).map
      (fun row => ⟨.table .table, row.name, row.name⟩) := by
  rw [← a.covers]
  simpa [Admission.schema, Silmaril.SQLite.Relational.Resolved.Schema.entries,
    Function.comp_def, assemble] using Proofs.Sqlite.Schema.LeafCatalog.entries a.bindings

theorem Binding.wf : b.table.WF :=
  Proofs.Sqlite.Schema.LeafCatalog.tableWF b

theorem Binding.supported : Projection.Supported b.table :=
  Proofs.Sqlite.Schema.LeafCatalog.supported b

theorem Binding.column (i : Fin b.cols.length) :
    b.table.column i = ⟨(b.cols.get i).name, .strict (b.cols.get i).type,
      none, (b.cols.get i).notNull⟩ ∧ b.table.source i = .supplied none :=
  ⟨rfl, rfl⟩

theorem Binding.organization : b.table.layout.organization = .rowid b.alias? := by
  cases ha : b.alias? <;> simp [Binding.table, Layout.organization, ha]

theorem Binding.primaryKey :
    (b.table.primaryKey?.map fun k => k.positions.columns) = b.alias?.map (fun i => [i]) := by
  cases ha : b.alias? <;>
    simp [Table.primaryKey?, Binding.table, ha, ColumnKey.positions, Silmaril.SQLite.Relational.Key.columns]

theorem Binding.noIndexes : b.table.indexes = [] := by
  cases ha : b.alias? <;> simp [Binding.table, Table.indexes, ha]

theorem Binding.alias_iff (i : Fin b.cols.length) :
    b.table.layout = .alias i .ordinary ↔ (b.cols.get i).rowidAlias = true := by
  rw [b.flags]
  cases ha : b.alias? <;> simp [Binding.table, ha]

/-- Hence every codec observation, including compact REAL readback, agrees. -/
theorem Binding.readerColumn_eq (i : Fin b.cols.length) : b.readerColumn i = b.cols.get i := by
  have flag : decide (b.alias? = some i) = (b.cols.get i).rowidAlias := by simp [← b.flags i]
  unfold readerColumn
  rw [b.organization]; simp only [flag]; rfl

/-- The whole decoded catalog row, including original SQL and root, is
recovered by rendering the resolved read descriptors. -/
theorem Binding.roundtrip :
    File.LeafCatalog.schema? b.table.name b.row.rootPage (List.ofFn b.readerColumn) = some b.row := by
  rw [funext b.readerColumn_eq, List.ofFn_get]
  exact b.rendered

/-- The physical NULL slot represents the signed tree key exactly at the
resolved alias. A non-NULL slot here is refused by this reader. -/
theorem Binding.aliasRead (i : Fin b.cols.length) (h : b.table.layout = .alias i .ordinary)
    (key : Int64) (slot : Value) :
    (b.cols.get i).read? key slot = if slot = .null then some (.integer key) else none := by
  have flag := (b.alias_iff i).1 h
  simp only [File.LeafCatalog.Column.read?, flag, ↓reduceIte]
  by_cases hs : slot = .null <;> simp [hs, guard]

end Silmaril.Formats.Sqlite.Schema.LeafCatalog
