module

public import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection.Defs
import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Thms
import Silmaril.Semantics.SQLite.Relational.Schema.Thms

public section

namespace Silmaril.Proofs.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection

open Silmaril.SQLite.Relational Silmaril.Relational
open Silmaril.Formats.Parquet
open Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection
open Silmaril.Formats.Sqlite.ResultInterop.Utf8 (Descriptor)

variable {Expr : Type} {schema : TableSchema Affinity Expr}
variable {sem : TableSemantics SqlValue Affinity Expr}

theorem resolve_ok_iff (integer text : String) (textFirst : Bool) (selection : Selection schema) :
    resolve schema integer text textFirst = .ok selection ↔
      schema.name selection.integer = integer ∧ schema.name selection.text = text ∧
      selection.textFirst = textFirst := by
  constructor
  · intro resolved
    unfold resolve at resolved
    cases foundInteger : schema.findColumn integer with
    | none => simp [foundInteger] at resolved
    | some i =>
      cases foundText : schema.findColumn text with
      | none => simp [foundInteger, foundText] at resolved
      | some t =>
        simp only [foundInteger, foundText] at resolved
        split at resolved
        · cases resolved
          exact ⟨(schema.findColumn_eq_some_iff _ _).mp foundInteger,
            (schema.findColumn_eq_some_iff _ _).mp foundText, rfl⟩
        · cases resolved
  · rintro ⟨hi, ht, ho⟩
    have foundInteger := (schema.findColumn_eq_some_iff _ _).mpr hi
    have foundText := (schema.findColumn_eq_some_iff _ _).mpr ht
    rcases selection with ⟨i, t, first, distinct⟩
    change first = textFirst at ho
    subst first
    simp [resolve, foundInteger, foundText, distinct]

theorem required_not_null (table : CheckedTable ValueModel.sqlValue sem schema)
    {row : TableRow ValueModel.sqlValue schema} (member : row ∈ table.rows) (i : schema.Index)
    (need : required schema i = true) : row.get i ≠ .null := by
  intro isNull
  have nullCheck : ValueModel.sqlValue.isNull (row.get i) = true :=
    (congrArg ValueModel.sqlValue.isNull isNull).trans rfl
  have checked := (table.property.1 row member).2
  simp only [TableSchema.rowChecks, Bool.and_eq_true] at checked
  simp only [required, Bool.or_eq_true, Bool.and_eq_true] at need
  rcases need with (declared | ⟨primary, inKey⟩) | aliased
  · have present := List.all_eq_true.mp checked.1.1.1 i (List.mem_finRange i)
    simp [declared, nullCheck] at present
  · cases pk : schema.primaryKey with
    | none => simp [pk] at inKey
    | some key =>
      have belongs : i ∈ key.columns := by simpa [pk] using inKey
      have all : (key.columns.all fun j => !(ValueModel.sqlValue.isNull (row.get j))) = true := by
        simpa [primary, pk] using checked.1.2
      have present := List.all_eq_true.mp all i belongs
      simp [nullCheck] at present
  · cases organization : schema.organization with
    | withoutRowid => simp [organization] at aliased
    | rowid column =>
      cases column with
      | none => simp [organization] at aliased
      | some j =>
        have same : j = i := by simpa [organization] using aliased
        subst j
        have noAlias : ValueModel.sqlValue.asRowId (row.get i) = none :=
          (congrArg ValueModel.sqlValue.asRowId isNull).trans rfl
        have present := checked.2
        rw [organization] at present
        change ((ValueModel.sqlValue.asRowId (row.get i)).isSome &&
          ValueModel.sqlValue.asRowId (row.get i) == row.rowId?) = true at present
        simp [noAlias] at present

theorem observe_eq (selection : Selection schema) (table : CheckedTable ValueModel.sqlValue sem schema) :
    observe selection table = table.rows.map (fun row =>
      if selection.textFirst then [row.get selection.text, row.get selection.integer]
      else [row.get selection.integer, row.get selection.text]) := by
  unfold observe Scan.Projection.project
  simp only [List.map_map]
  apply List.map_congr_left
  intro row _
  change [(scanRow row (selection.projection.index (0 : Fin 2))).getD .null,
    (scanRow row (selection.projection.index (1 : Fin 2))).getD .null] = _
  have stored (i : schema.Index) : (scanRow row i).getD .null = row.get i := by
    cases h : row.get i <;> simp [scanRow, h]
  simp only [Selection.projection, Selection.descriptor, Descriptor.arrange]
  cases selection.textFirst <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · change [(scanRow row selection.integer).getD .null, (scanRow row selection.text).getD .null] = _
    rw [stored, stored]
  · change [(scanRow row selection.text).getD .null, (scanRow row selection.integer).getD .null] = _
    rw [stored, stored]

theorem encode_readback {limits : FlatProjection.Events.Limits} {selection : Selection schema}
    {source : CheckedTable ValueModel.sqlValue sem schema} {wire : Silmaril.Formats.Bytes}
    (written : encode limits selection source = .ok wire) :
    ∃ table : Formats.Sqlite.ResultInterop.Utf8.Table selection.descriptor,
      Formats.Sqlite.ResultInterop.Utf8.toTable selection.descriptor (observe selection source) = .ok table ∧
      Formats.Sqlite.ResultInterop.Utf8.Parquet.decode limits selection.descriptor wire =
        .ok ⟨table, observe selection source⟩ := by
  unfold encode at written
  split at written
  · cases written
  · exact Formats.Sqlite.ResultInterop.Utf8.Parquet.decode_encode written

end Silmaril.Proofs.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection
