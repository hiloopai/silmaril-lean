module

public import Silmaril.Formats.Sqlite.Schema.IndexMetadata.Defs

/-! Soundness of a metadata binding. No parser, origin inference from
names alone, or assumptions about index contents. -/

@[expose] public section

namespace Silmaril.Formats.Sqlite.Schema.IndexMetadata

open Silmaril.SQLite.Relational (Key IndexColumn)
open Silmaril.SQLite.Relational.Resolved

variable {L : Language} {t : Table L} {obs : Observation} (b : Binding t obs)

/-- The existing relational catalog sees the same ordered column list,
effective collations, directions and uniqueness. There is no predicate. -/
theorem Binding.declaration :
    t.indexDecl b.index =
      ⟨t.name, b.key.columns.map (fun k =>
        IndexColumn.mk (.column (t.column k.value).name) (some k.collation) (k.direction == .desc)),
        b.origin.uniqueness == .unique, none⟩ := by
  unfold Binding.index
  cases b.origin <;>
    simp [Origin.index, Table.indexDecl, Key.columns, columnTerm, Origin.uniqueness, Function.comp_def]

theorem Binding.catalog :
    obs.catalog = [.text "index", .text (b.index.name t.name), .text t.name, .integer b.root,
      (b.origin.sql?.map Value.text).getD .null] := by
  have h := congrArg Observation.catalog b.faithful.symm
  cases ho : b.origin <;>
    simpa [describe, Binding.index, ho, Origin.index, Index.entryKind, EntryKind.typeName] using h

theorem Binding.summary :
    obs.summary = [.text t.name, .text (b.index.name t.name), flag (b.origin.uniqueness == .unique),
      .text b.origin.tag, .integer 0] := by
  have decl := b.declaration
  unfold Binding.index at decl
  simpa [describe, Binding.index, decl, flag] using congrArg Observation.summary b.faithful.symm

/-- The declared key accounts for all terms except the final rowid locator. -/
theorem Binding.xinfo :
    obs.terms = (b.key.columns.zipIdx.map fun (term, i) => termRow t (b.index.name t.name) i term) ++
      [rowidRow (b.index.name t.name) b.key.columns.length] :=
  congrArg Observation.terms b.faithful.symm

theorem Binding.sqlNull_iff :
    obs.catalog[4]? = some .null ↔ b.index.entryKind = .constraintIndex := by
  rw [b.catalog]
  cases ho : b.origin <;> simp [Binding.index, ho, Origin.sql?, Origin.index, Index.entryKind]

/-- Refuse a partial index even when all its key terms are named columns. -/
theorem reject_partial (h : obs.summary[4]? = some (.integer 1)) : resolve? t obs = none := by
  cases resolve? t obs with
  | none => rfl
  | some result => simp [result.summary] at h

theorem reject_clustered (pk : ColumnKey t.width) (h : t.layout = .withoutRowid pk) :
    resolve? t obs = none := by
  cases resolve? t obs with
  | none => rfl
  | some result => have ht := result.rowidTree; simp [h, Layout.tree] at ht

end Silmaril.Formats.Sqlite.Schema.IndexMetadata
