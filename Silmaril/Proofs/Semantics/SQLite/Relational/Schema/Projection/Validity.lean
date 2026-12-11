module

public import Silmaril.Semantics.SQLite.Relational.Schema.Projection.Defs

public section

namespace Silmaril.Proofs.SQLite.Schema.Projection

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.Resolved

variable {L : Language} (t : Table L)

theorem directInputs (h : Projection.Direct t) :
    ∀ i spec, (t.source i).generation = some spec →
      ∀ j ∈ spec.inputs, (t.source j).generation = none := by
  intro i spec hs j hj
  apply h i j
  cases s : t.source i with
  | supplied d => simp [s, Source.generation] at hs
  | generated storage e =>
    simp only [s, Source.generation, Option.some.injEq] at hs
    subst spec
    exact hj

theorem primarySupplied (h : t.WF) :
    ∀ key, t.primaryKey?.map ColumnKey.positions = some key →
      ∀ i ∈ key.columns, t.supplied i := by
  have valid := h.layout
  generalize hl : t.layout = layout at valid
  cases valid with
  | hidden => simp [Table.primaryKey?, hl]
  | indexed idx ordinary _ => simpa [Table.primaryKey?, hl] using ordinary
  | clustered pk ordinary => simpa [Table.primaryKey?, hl] using ordinary
  | «alias» i a ordinary _ =>
    simpa [Table.primaryKey?, hl, ColumnKey.positions, Key.columns] using ordinary

theorem organizationKey (h : t.WF) :
    match t.layout.organization with
    | .rowid none => True
    | .rowid (some i) => (t.column i).type.canAliasRowId = true ∧
        ∃ key, t.primaryKey?.map ColumnKey.positions = some key ∧ key.columns = [i]
    | .withoutRowid => (t.primaryKey?.map ColumnKey.positions).isSome = true := by
  cases hl : t.layout with
  | rowid pk => trivial
  | «alias» i a =>
    refine ⟨(h.aliasInteger hl).2, ⟨i, []⟩, ?_, rfl⟩
    simp [Table.primaryKey?, hl, ColumnKey.positions]
  | withoutRowid pk => simp [Layout.organization, Table.primaryKey?, hl]

end Silmaril.Proofs.SQLite.Schema.Projection
