module

public import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.Defs
import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Thms

public section

namespace Silmaril.Proofs.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection

open Silmaril.SQLite.Relational
open Silmaril.Formats.Sqlite.ResultInterop.Utf8
open Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection (StockDialect encodeWith)
open Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection (Selection observe)

variable {Expr : Type} {schema : TableSchema Affinity Expr}
variable {sem : TableSemantics SqlValue Affinity Expr}

theorem encodeWith_readback {stock : StockDialect} {limits : Csv.Limits} {selection : Selection schema}
    {source : CheckedTable ValueModel.sqlValue sem schema} {wire : Formats.Csv.Bytes}
    (written : encodeWith stock limits selection source = .ok wire) :
    ∃ table : Table selection.descriptor,
      toTable selection.descriptor (observe selection source) = .ok table ∧
      Csv.decode limits selection.descriptor wire stock.dialect = .ok ⟨table, observe selection source⟩ := by
  unfold encodeWith at written
  split at written
  · cases written
  · exact Csv.decode_encode written

end Silmaril.Proofs.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection
