module

public import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.Defs
import Silmaril.Proofs.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.Agreement
import Silmaril.Proofs.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.Preflight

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

/-- The preflight measures exactly the size of successful canonical TSV. -/
theorem measure_of_encode {limits : Csv.Limits} {selection : Selection schema}
    {source : CheckedTable ValueModel.sqlValue sem schema} {wire : Formats.Csv.Bytes}
    (written : encode limits selection source = .ok wire) :
    measure limits.maxRows selection source = .ok wire.length :=
  Proofs.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.measure_of_encode written

/-- Preflight preserves the stock projection writer's bytes and error payloads. -/
theorem encodePreflight_eq_encode (limits : Csv.Limits) (selection : Selection schema)
    (source : CheckedTable ValueModel.sqlValue sem schema) :
    encodePreflight limits selection source = encode limits selection source :=
  Proofs.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.encodePreflight_eq_encode limits selection source

/-- An over-limit measurement takes the refusal branch before serialization. -/
theorem encodePreflight_byteLimit {limits : Csv.Limits} {selection : Selection schema}
    {source : CheckedTable ValueModel.sqlValue sem schema} {size : Nat}
    (measured : measure limits.maxRows selection source = .ok size) (over : size > limits.maxBytes) :
    encodePreflight limits selection source = .error (.byteLimit limits.maxBytes size) :=
  Proofs.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.encodePreflight_byteLimit measured over

/-- Bounded typed readback preserves the snapshot's projected SQLite rows. -/
theorem encodePreflight_readback {limits : Csv.Limits} {selection : Selection schema}
    {source : CheckedTable ValueModel.sqlValue sem schema} {wire : Formats.Csv.Bytes}
    (written : encodePreflight limits selection source = .ok wire) :
    ∃ table : Table selection.descriptor,
      toTable selection.descriptor (observe selection source) = .ok table ∧
      Csv.decode limits selection.descriptor wire .tsv = .ok ⟨table, observe selection source⟩ :=
  Proofs.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.encodePreflight_readback written

end Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection
