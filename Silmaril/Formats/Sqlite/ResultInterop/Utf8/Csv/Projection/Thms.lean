module

public import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.Defs
import Silmaril.Proofs.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.Agreement

public section

namespace Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection

open Silmaril.SQLite.Relational
open Utf8.Parquet.Projection (Selection observe)

variable {Expr : Type} {schema : TableSchema Affinity Expr}
variable {sem : TableSemantics SqlValue Affinity Expr}

/-- Reading successful TSV output with the same descriptor and limits recovers
the exact checked projection, in its selected column order and original row order. -/
theorem encode_readback {limits : Csv.Limits} {selection : Selection schema}
    {source : CheckedTable ValueModel.sqlValue sem schema} {wire : Formats.Csv.Bytes}
    (written : encode limits selection source = .ok wire) :
    ∃ table : Table selection.descriptor,
      toTable selection.descriptor (observe selection source) = .ok table ∧
      Csv.decode limits selection.descriptor wire .tsv = .ok ⟨table, observe selection source⟩ :=
  Proofs.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.encode_readback written

end Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection
