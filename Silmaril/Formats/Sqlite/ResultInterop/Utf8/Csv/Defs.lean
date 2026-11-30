module

public import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Defs
public import Silmaril.Formats.Csv.Typed.Utf8.Bounded.Defs
public import Silmaril.Formats.Csv.Typed.Codecs.Defs

/-! Bounded typed CSV and TSV for the representable subset of the SQLite TEXT profile. -/

@[expose] public section

namespace Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv

open Silmaril.SQLite.Relational
open Silmaril.Formats.Arrow (Value)
open Silmaril.Formats.Arrow.MixedFlat.Events (Cell)
open Silmaril.Formats.Csv hiding encode decode
open Silmaril.Formats.Csv.Utf8 (Dialect)

structure Limits where
  maxBytes : Nat := 128 * 1024 * 1024
  maxRows : Nat := 1024 * 1024

inductive Error where
  | result (cause : Utf8.Error)
  | wire (cause : Typed.Error)
  | rowLimit (maximum : Nat)
  | byteLimit (maximum actual : Nat)
  deriving DecidableEq, Repr

structure Readback (descriptor : Descriptor) where
  table : Table descriptor
  rows : List (List SqlValue)

def csvSchema (descriptor : Descriptor) : Typed.Schema Column :=
  let schema := descriptor.schema
  let columns := descriptor.arrange Column.integer Column.text
  ⟨schema.width, fun i => ((schema.kind i).1.name.toUTF8.data.toList,
    Fin.cases columns.1 (fun _ => columns.2) i)⟩

def codecs (column : Column) : Typed.CellCodec Cell where
  print value :=
    match column, value with
    | .integer, .primitive (.int32 n) => Typed.Codecs.int32.print n
    | .text, .primitive (.utf8 s) => Typed.Utf8.string.print s
    | _, _ => none
  parse bytes :=
    match column with
    | .integer => (Typed.Codecs.int32.parse bytes).map (Cell.primitive ∘ Value.int32)
    | .text => (Typed.Utf8.string.parse bytes).map (Cell.primitive ∘ Value.utf8)

/-- Check the row cap before constructing a typed table. The existing UTF-8
encoder checks the wire alphabet. The byte cap applies to the complete wire. -/
def encode (limits : Limits) (descriptor : Descriptor) (source : List (List SqlValue))
    (dialect : Dialect := .csv) : Except Error Silmaril.Formats.Csv.Bytes :=
  if source.length > limits.maxRows then .error (.rowLimit limits.maxRows)
  else do
    let table ← (toTable descriptor source).mapError .result
    let wire ← (Typed.Utf8.encode (csvSchema descriptor) codecs table dialect).mapError .wire
    if wire.length > limits.maxBytes then .error (.byteLimit limits.maxBytes wire.length)
    else .ok wire

/-- Check the byte cap before parsing, retain at most the permitted number of
data rows, and enforce the declared nullability on the completed table. -/
def decode (limits : Limits) (descriptor : Descriptor) (wire : Silmaril.Formats.Csv.Bytes)
    (dialect : Dialect := .csv) : Except Error (Readback descriptor) :=
  if wire.length > limits.maxBytes then .error (.byteLimit limits.maxBytes wire.length)
  else do
    let table ← (Typed.Utf8.Bounded.decode limits.maxRows (csvSchema descriptor) codecs wire dialect).mapError fun
      | .csv cause => Error.wire cause
      | .rowLimit => Error.rowLimit limits.maxRows
    (fromTable descriptor table).mapError Error.result |>.map (Readback.mk table)

end Silmaril.Formats.Sqlite.ResultInterop.Utf8.Csv
