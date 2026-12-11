module

public import Silmaril.Formats.Sqlite.Schema.InlinePrimary.Defs
import Silmaril.Proofs.Formats.Sqlite.Schema.InlinePrimary

public section
namespace Silmaril.Formats.Sqlite.Schema.InlinePrimary.Elaboration

open Silmaril.SQLite.Relational.Resolved

variable {format : Nat} {row : Integrity.SchemaRow} {cols : Columns}
  (e : Elaboration format row cols) (L : Language)

/-- For these candidate columns, the entire stored declaration uniquely
determines the inline position, effective direction and storage choice. -/
theorem source_iff (p : Inline cols.length) :
    p.sql row.name cols = row.sql ↔ p = e.primary :=
  Proofs.Formats.Sqlite.Schema.InlinePrimary.source_iff e p

theorem wf : (e.table L).WF :=
  Proofs.Formats.Sqlite.Schema.InlinePrimary.wf e L

theorem columns (i : Fin cols.length) :
    (e.table L).name = row.tableName ∧ (e.table L).column i = cols.get i ∧
      (e.table L).source i = .supplied none :=
  ⟨e.owner.2.1.symm, rfl, rfl⟩

theorem primaryKey : (e.table L).primaryKey? = some e.primary.key :=
  Proofs.Formats.Sqlite.Schema.InlinePrimary.primaryKey e L

theorem tree : (e.table L).layout.tree = e.primary.tree := by
  cases ht : e.primary.tree <;> simp only [table, Inline.layout, ht]
  · split <;> rfl
  · rfl

theorem alias_iff :
    (e.table L).layout = .alias e.primary.position .ordinary ↔
      e.primary.tree = .table ∧ (cols.get e.primary.position).type.canAliasRowId = true ∧
        e.primary.direction = .asc := by
  simp only [table, Inline.layout]
  cases e.primary.tree <;> simp

theorem alias_entries (h : (e.table L).layout = .alias e.primary.position .ordinary) :
    (e.table L).entries = [⟨.table .table, row.name, row.name⟩] := by
  simp only [Table.entries, Table.indexes, h]
  rfl

theorem clustered (h : e.primary.tree = .index) :
    (e.table L).layout = .withoutRowid e.primary.key ∧
      (e.table L).entries = [⟨.table .index, row.name, row.name⟩] := by
  simp [table, Inline.layout, h, Table.entries, Table.indexes, Layout.tree]

theorem indexed (h : e.primary.tree = .table)
    (hi : ¬ ((cols.get e.primary.position).type.canAliasRowId = true ∧ e.primary.direction = .asc)) :
    (e.table L).layout = .rowid (some ⟨0, e.primary.key⟩) ∧
      (e.table L).entries = [⟨.table .table, row.name, row.name⟩,
        ⟨.constraintIndex, (ConstraintIndex.mk 0 e.primary.key).name row.name, row.name⟩] := by
  simp only [table, Inline.layout, h, ite_eq_right hi]
  exact ⟨trivial, rfl⟩

theorem fragmentWF : (e.fragment L).WF :=
  Proofs.Formats.Sqlite.Schema.InlinePrimary.fragmentWF e L

end Silmaril.Formats.Sqlite.Schema.InlinePrimary.Elaboration
