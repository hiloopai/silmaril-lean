module

public import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.Defs
import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Thms

public section

namespace Silmaril.Proofs.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection

open Silmaril.SQLite.Relational
open Silmaril.Formats.Sqlite.ResultInterop.Utf8
open Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection (encode)
open Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection (Selection observe)

variable {Expr : Type} {schema : TableSchema Affinity Expr}
variable {sem : TableSemantics SqlValue Affinity Expr}

theorem encode_readback {limits : Csv.Limits} {selection : Selection schema}
    {source : CheckedTable ValueModel.sqlValue sem schema} {wire : Formats.Csv.Bytes}
    (written : encode limits selection source = .ok wire) :
    ∃ table : Table selection.descriptor,
      toTable selection.descriptor (observe selection source) = .ok table ∧
      Csv.decode limits selection.descriptor wire .tsv = .ok ⟨table, observe selection source⟩ := by
  unfold encode at written
  split at written
  · cases written
  · exact Csv.decode_encode written

end Silmaril.Proofs.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection
