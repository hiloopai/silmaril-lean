module

public import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection.Defs
public import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Defs

/-! Bounded typed TSV export of the existing checked SQLite table projection. -/

@[expose] public section

namespace Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection

open Silmaril.SQLite.Relational
open Utf8.Parquet.Projection (Selection observe)

variable {Expr : Type} {schema : TableSchema Affinity Expr}
variable {sem : TableSemantics SqlValue Affinity Expr}

/-- Check the row cap before allocating the projection, then use the existing
typed TSV codec with its tab separator, doubled quotes and CRLF records. -/
def encode (limits : Csv.Limits) (selection : Selection schema)
    (source : CheckedTable ValueModel.sqlValue sem schema) : Except Csv.Error Formats.Csv.Bytes :=
  if source.rows.length > limits.maxRows then .error (.rowLimit limits.maxRows)
  else Csv.encode limits selection.descriptor (observe selection source) .tsv

end Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection
