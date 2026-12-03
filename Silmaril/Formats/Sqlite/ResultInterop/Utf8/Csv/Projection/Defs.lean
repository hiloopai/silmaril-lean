module

public import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection.Defs
public import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Defs

/-! Exact wire preflight for stock typed CSV and TSV over the checked SQLite projection. -/

@[expose] public section

namespace Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection

open Silmaril.SQLite.Relational
open Utf8.Parquet.Projection (Selection observe)

/-- The two stock double-quoted CRLF dialects of this preflight. -/
inductive StockDialect where
  | csv
  | tsv

def StockDialect.dialect : StockDialect → Formats.Csv.Utf8.Dialect
  | .csv => .csv
  | .tsv => .tsv

namespace Internal

open Formats.Csv
open Formats.Csv.Internal (fieldDataFor quote)
open Formats.Arrow.MixedFlat.Events (Cell)

/-- Read the original string bytes directly. Count one byte per input octet,
    plus one for each doubled quote. `total` includes any fixed field framing. -/
def measureTextFromWith (stock : StockDialect) (text : String) (offset total : Nat) : Option Nat :=
  if h : offset < text.utf8ByteSize then
    let byte := text.getUTF8Byte ⟨offset⟩ h
    if fieldDataFor stock.dialect.alphabet byte then
      measureTextFromWith stock text (offset + 1) (total + if byte = quote then 2 else 1)
    else none
  else some total
termination_by text.utf8ByteSize - offset

/-- Canonical unsigned decimal width, including the single digit for zero. -/
def decimalWidth (value : Nat) : Nat :=
  if value < 10 then 1 else decimalWidth (value / 10) + 1
termination_by value
decreasing_by omega

def measureCellWith (stock : StockDialect) (column : Column) (index : Nat) :
    Option Cell → Except Typed.Error (Option Nat)
  | none => .ok (some 3)
  | some value =>
    match column, value with
    | .integer, .primitive (.int32 n) =>
      .ok (some (3 + decimalWidth n.toInt.natAbs + if n.toInt < 0 then 1 else 0))
    | .text, .primitive (.utf8 text) => .ok (measureTextFromWith stock text 0 3)
    | _, _ => .error (.printCell index)

/-- Two measured quoted fields, a single-byte delimiter and CRLF. -/
def measureRecord (first second : Option Nat) : Option Nat := do
  return (← first) + 1 + (← second) + 2

def measureHeaderWith (stock : StockDialect) (descriptor : Descriptor) : Option Nat :=
  let names := descriptor.arrange descriptor.integer.1 descriptor.text.1
  measureRecord (measureTextFromWith stock names.1 0 2) (measureTextFromWith stock names.2 0 2)

def measureRowWith (stock : StockDialect) (descriptor : Descriptor) (row : Utf8.Row descriptor) :
    Except Typed.Error (Option Nat) := do
  let columns := descriptor.arrange Column.integer Column.text
  let first ← measureCellWith stock columns.1 0 (row (0 : Fin 2))
  let second ← measureCellWith stock columns.2 1 (row (1 : Fin 2))
  return measureRecord first second

def addSize (first second : Option Nat) : Option Nat := do
  return (← first) + (← second)

/-- Keep lexical refusal separate until all typed cells have been checked,
    matching the stock writer's export-then-render error order. -/
def measureTableWith (stock : StockDialect) (descriptor : Descriptor) (table : Table descriptor) :
    Except Typed.Error Nat := do
  let size ← table.foldlM (fun total row => (measureRowWith stock descriptor row).map (addSize total))
    (measureHeaderWith stock descriptor)
  match size with
  | some size => .ok size
  | none => .error .unrepresentableWire

abbrev measureTextFrom := measureTextFromWith .tsv
abbrev measureCell := measureCellWith .tsv
abbrev measureHeader := measureHeaderWith .tsv
abbrev measureRow := measureRowWith .tsv
abbrev measureTable := measureTableWith .tsv

end Internal

variable {Expr : Type} {schema : TableSchema Affinity Expr}
variable {sem : TableSemantics SqlValue Affinity Expr}

/-- Export the checked projection with the stock writer and its post-render cap. -/
def encodeWith (stock : StockDialect) (limits : Csv.Limits) (selection : Selection schema)
    (source : CheckedTable ValueModel.sqlValue sem schema) : Except Csv.Error Formats.Csv.Bytes :=
  if source.rows.length > limits.maxRows then .error (.rowLimit limits.maxRows)
  else Csv.encode limits selection.descriptor (observe selection source) stock.dialect

namespace Internal

def prepareWith (stock : StockDialect) (maxRows : Nat) (selection : Selection schema)
    (source : CheckedTable ValueModel.sqlValue sem schema) :
    Except Csv.Error (Nat × Table selection.descriptor) :=
  if source.rows.length > maxRows then .error (.rowLimit maxRows)
  else do
    let table ← (toTable selection.descriptor (observe selection source)).mapError .result
    let size ← (measureTableWith stock selection.descriptor table).mapError .wire
    return (size, table)

abbrev prepare (maxRows : Nat) (selection : Selection schema)
    (source : CheckedTable ValueModel.sqlValue sem schema) :=
  prepareWith .tsv maxRows selection source

end Internal

/-- Measure the complete canonical wire in bytes, including its header and
    final CRLF. The row cap applies before the ordered projection. -/
def measureWith (stock : StockDialect) (maxRows : Nat) (selection : Selection schema)
    (source : CheckedTable ValueModel.sqlValue sem schema) : Except Csv.Error Nat :=
  (Internal.prepareWith stock maxRows selection source).map Prod.fst

/-- Apply the exact wire budget before invoking the stock typed writer.
    Projection and SQLite-to-typed row validation precede the wire check. -/
def encodePreflightWith (stock : StockDialect) (limits : Csv.Limits) (selection : Selection schema)
    (source : CheckedTable ValueModel.sqlValue sem schema) : Except Csv.Error Formats.Csv.Bytes := do
  let (size, table) ← Internal.prepareWith stock limits.maxRows selection source
  if size > limits.maxBytes then .error (.byteLimit limits.maxBytes size)
  else
    (Formats.Csv.Typed.Utf8.encode (csvSchema selection.descriptor) codecs table stock.dialect).mapError .wire

/-- Write stock tab-separated output for the checked projection. -/
def encode (limits : Csv.Limits) (selection : Selection schema)
    (source : CheckedTable ValueModel.sqlValue sem schema) : Except Csv.Error Formats.Csv.Bytes :=
  encodeWith .tsv limits selection source

/-- Measure the complete canonical TSV in bytes. -/
def measure (maxRows : Nat) (selection : Selection schema)
    (source : CheckedTable ValueModel.sqlValue sem schema) : Except Csv.Error Nat :=
  measureWith .tsv maxRows selection source

/-- Check the exact stock TSV extent before serialization. -/
def encodePreflight (limits : Csv.Limits) (selection : Selection schema)
    (source : CheckedTable ValueModel.sqlValue sem schema) : Except Csv.Error Formats.Csv.Bytes :=
  encodePreflightWith .tsv limits selection source

end Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection
