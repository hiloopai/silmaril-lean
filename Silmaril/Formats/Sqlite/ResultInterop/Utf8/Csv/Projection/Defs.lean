module

public import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection.Defs
public import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Defs

/-! Bounded typed TSV export of the existing checked SQLite table projection. -/

@[expose] public section

namespace Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection

open Silmaril.SQLite.Relational
open Utf8.Parquet.Projection (Selection observe)

namespace Internal

open Formats.Csv
open Formats.Csv.Internal (fieldDataFor quote)
open Formats.Arrow.MixedFlat.Events (Cell)

/-- Read the original string bytes directly. Count one byte per input octet,
    plus one for each doubled quote. `total` includes any fixed field framing. -/
def measureTextFrom (text : String) (offset total : Nat) : Option Nat :=
  if h : offset < text.utf8ByteSize then
    let byte := text.getUTF8Byte ⟨offset⟩ h
    if fieldDataFor Formats.Csv.Utf8.Dialect.tsv.alphabet byte then
      measureTextFrom text (offset + 1) (total + if byte = quote then 2 else 1)
    else none
  else some total
termination_by text.utf8ByteSize - offset

/-- Canonical unsigned decimal width, including the single digit for zero. -/
def decimalWidth (value : Nat) : Nat :=
  if value < 10 then 1 else decimalWidth (value / 10) + 1
termination_by value
decreasing_by omega

def measureCell (column : Column) (index : Nat) : Option Cell → Except Typed.Error (Option Nat)
  | none => .ok (some 3)
  | some value =>
    match column, value with
    | .integer, .primitive (.int32 n) =>
      .ok (some (3 + decimalWidth n.toInt.natAbs + if n.toInt < 0 then 1 else 0))
    | .text, .primitive (.utf8 text) => .ok (measureTextFrom text 0 3)
    | _, _ => .error (.printCell index)

/-- Two measured quoted fields, one tab and a two-byte CRLF. -/
def measureRecord (first second : Option Nat) : Option Nat := do
  return (← first) + 1 + (← second) + 2

def measureHeader (descriptor : Descriptor) : Option Nat :=
  let names := descriptor.arrange descriptor.integer.1 descriptor.text.1
  measureRecord (measureTextFrom names.1 0 2) (measureTextFrom names.2 0 2)

def measureRow (descriptor : Descriptor) (row : Utf8.Row descriptor) : Except Typed.Error (Option Nat) := do
  let columns := descriptor.arrange Column.integer Column.text
  let first ← measureCell columns.1 0 (row (0 : Fin 2))
  let second ← measureCell columns.2 1 (row (1 : Fin 2))
  return measureRecord first second

def addSize (first second : Option Nat) : Option Nat := do
  return (← first) + (← second)

/-- Keep lexical refusal separate until all typed cells have been checked,
    matching the stock writer's export-then-render error order. -/
def measureTable (descriptor : Descriptor) (table : Table descriptor) : Except Typed.Error Nat := do
  let size ← table.foldlM (fun total row => (measureRow descriptor row).map (addSize total))
    (measureHeader descriptor)
  match size with
  | some size => .ok size
  | none => .error .unrepresentableWire

end Internal

variable {Expr : Type} {schema : TableSchema Affinity Expr}
variable {sem : TableSemantics SqlValue Affinity Expr}

/-- Check the row cap before allocating the projection, then use the existing
typed TSV codec with its tab separator, doubled quotes and CRLF records. -/
def encode (limits : Csv.Limits) (selection : Selection schema)
    (source : CheckedTable ValueModel.sqlValue sem schema) : Except Csv.Error Formats.Csv.Bytes :=
  if source.rows.length > limits.maxRows then .error (.rowLimit limits.maxRows)
  else Csv.encode limits selection.descriptor (observe selection source) .tsv

namespace Internal

def prepare (maxRows : Nat) (selection : Selection schema)
    (source : CheckedTable ValueModel.sqlValue sem schema) :
    Except Csv.Error (Nat × Table selection.descriptor) :=
  if source.rows.length > maxRows then .error (.rowLimit maxRows)
  else do
    let table ← (toTable selection.descriptor (observe selection source)).mapError .result
    let size ← (measureTable selection.descriptor table).mapError .wire
    return (size, table)

end Internal

/-- Measure the complete canonical TSV in bytes, including its header and
    final CRLF. The row cap applies before the ordered projection. -/
def measure (maxRows : Nat) (selection : Selection schema)
    (source : CheckedTable ValueModel.sqlValue sem schema) : Except Csv.Error Nat :=
  (Internal.prepare maxRows selection source).map Prod.fst

/-- Apply the exact wire budget before invoking the stock typed writer.
    Projection and SQLite-to-typed row validation precede the wire check. -/
def encodePreflight (limits : Csv.Limits) (selection : Selection schema)
    (source : CheckedTable ValueModel.sqlValue sem schema) : Except Csv.Error Formats.Csv.Bytes := do
  let (size, table) ← Internal.prepare limits.maxRows selection source
  if size > limits.maxBytes then .error (.byteLimit limits.maxBytes size)
  else (Formats.Csv.Typed.Utf8.encode (csvSchema selection.descriptor) codecs table .tsv).mapError .wire

end Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv.Projection
