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

/-- Exact table measurement shares the stock typed writer's error order. -/
theorem measureTableWith_eq (stock : StockDialect) (descriptor : Descriptor) (table : Table descriptor) :
    Internal.measureTableWith stock descriptor table =
      (Formats.Csv.Typed.Utf8.encode (csvSchema descriptor) codecs table stock.dialect).map List.length :=
  Proofs.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.measureTableWith_eq stock descriptor table

/-- The measured extent is the stock writer's complete byte length. -/
theorem measureWith_of_encodeWith {stock : StockDialect} {limits : Csv.Limits}
    {selection : Selection schema} {source : CheckedTable ValueModel.sqlValue sem schema}
    {wire : Formats.Csv.Bytes} (written : encodeWith stock limits selection source = .ok wire) :
    measureWith stock limits.maxRows selection source = .ok wire.length :=
  Proofs.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.measureWith_of_encodeWith written

/-- The preflight preserves the stock writer's bytes and errors for either dialect. -/
theorem encodePreflightWith_eq_encodeWith (stock : StockDialect) (limits : Csv.Limits)
    (selection : Selection schema) (source : CheckedTable ValueModel.sqlValue sem schema) :
    encodePreflightWith stock limits selection source = encodeWith stock limits selection source :=
  Proofs.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.encodePreflightWith_eq_encodeWith
    stock limits selection source

/-- An over-limit measurement refuses before serialization and reports the exact extent. -/
theorem encodePreflightWith_byteLimit {stock : StockDialect} {limits : Csv.Limits}
    {selection : Selection schema} {source : CheckedTable ValueModel.sqlValue sem schema} {size : Nat}
    (measured : measureWith stock limits.maxRows selection source = .ok size) (over : size > limits.maxBytes) :
    encodePreflightWith stock limits selection source = .error (.byteLimit limits.maxBytes size) :=
  Proofs.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.encodePreflightWith_byteLimit measured over

/-- A successful measurement admits the output at the exact byte cap. -/
theorem encodePreflightWith_atSize {stock : StockDialect} {maxRows : Nat}
    {selection : Selection schema} {source : CheckedTable ValueModel.sqlValue sem schema} {size : Nat}
    (measured : measureWith stock maxRows selection source = .ok size) :
    ∃ wire, encodePreflightWith stock ⟨size, maxRows⟩ selection source = .ok wire ∧
      wire.length = size :=
  Proofs.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.encodePreflightWith_atSize measured

/-- Bounded readback recovers the selected typed columns and original row order. -/
theorem encodePreflightWith_readback {stock : StockDialect} {limits : Csv.Limits}
    {selection : Selection schema} {source : CheckedTable ValueModel.sqlValue sem schema}
    {wire : Formats.Csv.Bytes} (written : encodePreflightWith stock limits selection source = .ok wire) :
    ∃ table : Table selection.descriptor,
      toTable selection.descriptor (observe selection source) = .ok table ∧
      Csv.decode limits selection.descriptor wire stock.dialect = .ok ⟨table, observe selection source⟩ :=
  Proofs.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.encodePreflightWith_readback written

/-- Reading successful TSV output with the same descriptor and limits recovers
the exact checked projection, in its selected column order and original row order. -/
theorem encode_readback {limits : Csv.Limits} {selection : Selection schema}
    {source : CheckedTable ValueModel.sqlValue sem schema} {wire : Formats.Csv.Bytes}
    (written : encode limits selection source = .ok wire) :
    ∃ table : Table selection.descriptor,
      toTable selection.descriptor (observe selection source) = .ok table ∧
      Csv.decode limits selection.descriptor wire .tsv = .ok ⟨table, observe selection source⟩ :=
  Proofs.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection.encodeWith_readback (stock := .tsv) written

/-- The preflight measures exactly the size of successful canonical TSV. -/
theorem measure_of_encode {limits : Csv.Limits} {selection : Selection schema}
    {source : CheckedTable ValueModel.sqlValue sem schema} {wire : Formats.Csv.Bytes}
    (written : encode limits selection source = .ok wire) :
    measure limits.maxRows selection source = .ok wire.length :=
  measureWith_of_encodeWith (stock := .tsv) written

/-- Preflight preserves the stock projection writer's bytes and error payloads. -/
theorem encodePreflight_eq_encode (limits : Csv.Limits) (selection : Selection schema)
    (source : CheckedTable ValueModel.sqlValue sem schema) :
    encodePreflight limits selection source = encode limits selection source :=
  encodePreflightWith_eq_encodeWith .tsv limits selection source

/-- An over-limit measurement takes the refusal branch before serialization. -/
theorem encodePreflight_byteLimit {limits : Csv.Limits} {selection : Selection schema}
    {source : CheckedTable ValueModel.sqlValue sem schema} {size : Nat}
    (measured : measure limits.maxRows selection source = .ok size) (over : size > limits.maxBytes) :
    encodePreflight limits selection source = .error (.byteLimit limits.maxBytes size) :=
  encodePreflightWith_byteLimit (stock := .tsv) measured over

/-- Bounded typed readback preserves the snapshot's projected SQLite rows. -/
theorem encodePreflight_readback {limits : Csv.Limits} {selection : Selection schema}
    {source : CheckedTable ValueModel.sqlValue sem schema} {wire : Formats.Csv.Bytes}
    (written : encodePreflight limits selection source = .ok wire) :
    ∃ table : Table selection.descriptor,
      toTable selection.descriptor (observe selection source) = .ok table ∧
      Csv.decode limits selection.descriptor wire .tsv = .ok ⟨table, observe selection source⟩ :=
  encodePreflightWith_readback (stock := .tsv) written

end Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection
