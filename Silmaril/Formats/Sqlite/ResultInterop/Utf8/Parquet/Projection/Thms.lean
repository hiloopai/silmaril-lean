module

public import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection.Defs
import Silmaril.Proofs.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection.Agreement

public section

namespace Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection

open Silmaril.SQLite.Relational
open Silmaril.Formats.Parquet

variable {Expr : Type} {schema : TableSchema Affinity Expr}
variable {sem : TableSemantics SqlValue Affinity Expr}

/-- Resolution gives exactly the normalized column names and the requested order. -/
theorem resolve_ok_iff (integer text : String) (textFirst : Bool) (selection : Selection schema) :
    resolve schema integer text textFirst = .ok selection ↔
      schema.name selection.integer = integer ∧ schema.name selection.text = text ∧
      selection.textFirst = textFirst :=
  Proofs.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection.resolve_ok_iff integer text textFirst selection

/-- Every required flag propagated to the interchange schema is justified by
an enforced table constraint at the selected column. -/
theorem required_not_null (table : CheckedTable ValueModel.sqlValue sem schema)
    {row : TableRow ValueModel.sqlValue schema} (member : row ∈ table.rows) (i : schema.Index)
    (need : required schema i = true) : row.get i ≠ .null :=
  Proofs.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection.required_not_null table member i need

/-- The projection reads the exact stored cells from the ordered input list.
It preserves the number and position of every row, including duplicates. -/
theorem observe_eq (selection : Selection schema) (table : CheckedTable ValueModel.sqlValue sem schema) :
    observe selection table = table.rows.map (fun row =>
      if selection.textFirst then [row.get selection.text, row.get selection.integer]
      else [row.get selection.integer, row.get selection.text]) :=
  Proofs.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection.observe_eq selection table

/-- The emitted Parquet bytes agree exactly with the checked table projection
and with its typed materialized-result observation. -/
theorem encode_readback {limits : FlatProjection.Events.Limits} {selection : Selection schema}
    {source : CheckedTable ValueModel.sqlValue sem schema} {wire : Silmaril.Formats.Bytes}
    (written : encode limits selection source = .ok wire) :
    ∃ table : Utf8.Table selection.descriptor,
      Utf8.toTable selection.descriptor (observe selection source) = .ok table ∧
      Parquet.decode limits selection.descriptor wire = .ok ⟨table, observe selection source⟩ :=
  Proofs.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection.encode_readback written

end Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection
