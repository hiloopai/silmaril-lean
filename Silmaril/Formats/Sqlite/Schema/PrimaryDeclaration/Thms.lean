module

public import Silmaril.Formats.Sqlite.Schema.PrimaryDeclaration.Defs
public import Silmaril.Formats.Sqlite.Schema.InlinePrimary.Thms
import Silmaril.Proofs.Formats.Sqlite.Schema.PrimaryDeclaration

public section
namespace Silmaril.Formats.Sqlite.Schema.PrimaryDeclaration

open Silmaril.SQLite.Relational.Resolved

variable {fmt : Nat} {owner : String} {cols : InlinePrimary.Columns} {c : Clause cols.length}
  {row : Integrity.SchemaRow}

namespace Resolution

variable (r : Resolution fmt owner cols c) (L : Language)

/-- Every original ordinal has exactly one matching position, collation and direction. -/
theorem terms : List.Forall₂ (Binds cols) (c.terms cols).columns r.key.columns :=
  Proofs.Formats.Sqlite.Schema.PrimaryDeclaration.terms r

/-- Every resolution, including ofInline, is exactly the resolver output. -/
theorem selected : resolve fmt owner cols c = .ok r :=
  Proofs.Formats.Sqlite.Schema.PrimaryDeclaration.selected r

theorem unique (s : Resolution fmt owner cols c) : r = s := by
  have h := Option.some.inj (r.resolved.symm.trans s.resolved)
  cases r; cases s; cases h; rfl

theorem wf : (r.table L).WF :=
  Proofs.Formats.Sqlite.Schema.PrimaryDeclaration.wf r L

theorem alias_iff :
    (r.table L).layout = .alias r.key.first.value .ordinary ↔ c.tree = .table ∧ r.AliasEligible := by
  simp only [table, layout]
  cases c.tree <;> simp

/-- A table-level DESC can designate the alias. The logical rowid key
is ascending even then. The declaration's direction remains in r.key. -/
theorem alias_key (ht : c.tree = .table) (ha : r.AliasEligible) :
    (r.table L).primaryKey? = some ⟨⟨r.key.first.value, "binary", .asc⟩, []⟩ ∧
    (r.table L).entries = [⟨.table .table, owner, owner⟩] := by
  simp only [table, layout, ht, ite_eq_left ha, Table.primaryKey?, Table.collation,
    (r.plain _).2, Option.getD_none]
  exact ⟨trivial, rfl⟩

theorem indexed (ht : c.tree = .table) (ha : ¬ r.AliasEligible) :
    (r.table L).layout = .rowid (some ⟨0, r.key⟩) ∧
    (r.table L).primaryKey? = some r.key ∧
    (r.table L).entries = [⟨.table .table, owner, owner⟩,
      ⟨.constraintIndex, (ConstraintIndex.mk 0 r.key).name owner, owner⟩] := by
  simp only [Table.primaryKey?, table, layout, ht, ite_eq_right ha]
  exact ⟨trivial, rfl, rfl⟩

theorem clustered (ht : c.tree = .index) :
    (r.table L).layout = .withoutRowid r.key ∧
    (r.table L).primaryKey? = some r.key ∧
    (r.table L).entries = [⟨.table .index, owner, owner⟩] := by
  simp only [Table.primaryKey?, table, layout, ht]
  exact ⟨trivial, trivial, rfl⟩

end Resolution

/-- Field expectation of the indexed branch. No physical existence claim. -/
theorem constraint_fields (root : Nat) (sql : Option String) :
    EntryKind.constraintIndex.fieldsFit (some root) sql = true ↔ 1 < root ∧ sql = none := by
  cases sql <;> simp [EntryKind.fieldsFit, EntryKind.tree?]

theorem inline_table (e : InlinePrimary.Elaboration fmt row cols) (L : Language) :
    (ofInline e).table L = e.table L :=
  Proofs.Formats.Sqlite.Schema.PrimaryDeclaration.inline_table L e

theorem CatalogEvidence.inline_sql {p : InlinePrimary.Inline cols.length}
    (h : CatalogEvidence fmt row cols (.onColumn p)) : p.sql row.name cols = row.sql := by
  cases h with | inlineKey e => exact (e.source_iff _).mpr rfl

/-- Until a complete source witness is added, table constraints have
structural elaboration only. -/
theorem no_table_evidence {kind terms} :
    ¬ CatalogEvidence fmt row cols (.onTable kind terms) := by intro h; cases h

end Silmaril.Formats.Sqlite.Schema.PrimaryDeclaration
