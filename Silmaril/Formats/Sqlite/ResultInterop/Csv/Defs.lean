module

public import Silmaril.Formats.Sqlite.ResultInterop.Defs
public import Silmaril.Formats.Csv.Typed.Utf8.Bounded.Defs
public import Silmaril.Formats.Csv.Typed.Codecs.Defs
public import Silmaril.Formats.Csv.Typed.Codecs.Hex.Defs

/-! Bounded typed UTF-8 CSV and TSV for materialized SQLite results. -/

@[expose] public section

namespace Silmaril.Formats.Sqlite.ResultInterop.Csv

open Silmaril.Relational Silmaril.SQLite.Relational
open Silmaril.Formats.Csv hiding encode decode
open Silmaril.Formats.Csv.Utf8 (Dialect)
open Silmaril.Formats.Relational.NamedTable.MixedIpc (Descriptor Kind Cell)

structure Limits where
  maxBytes : Nat := 128 * 1024 * 1024
  maxRows : Nat := 1024 * 1024

inductive Error where
  | result (cause : ResultInterop.Error)
  | csv (cause : Typed.Error)
  | byteLimit (maximum actual : Nat)
  | rowLimit (maximum : Nat)
  deriving DecidableEq, Repr

/-- Both observations share the caller's ordered descriptor. -/
structure Readback (descriptor : Descriptor) where
  table : Scan.Table descriptor.schema Cell
  rows : List (List SqlValue)

/-- Keep the positional kinds and turn each projected name into a UTF-8 header field. -/
def csvSchema (descriptor : Descriptor) : Typed.Schema Kind :=
  let schema := descriptor.schema
  ⟨schema.width, fun i => ((schema.kind i).1.1.toUTF8.data.toList, (schema.kind i).2)⟩

def codecs : (kind : Kind) → Typed.CellCodec (Cell kind)
  | .int32 => Typed.Codecs.int32
  | .binaryView => Typed.Codecs.Hex.codec

/-- Check the row cap and SQLite storage profile, then render the complete result.
The wire byte cap is checked on the rendered bytes, including the header. -/
def encode (limits : Limits) (descriptor : Descriptor) (rows : List (List SqlValue))
    (dialect : Dialect := .csv) : Except Error Silmaril.Formats.Csv.Bytes :=
  if rows.length > limits.maxRows then .error (.rowLimit limits.maxRows)
  else do
    let table ← (ResultInterop.toTable descriptor rows).mapError .result
    let wire ← (Typed.Utf8.encode (csvSchema descriptor) codecs table dialect).mapError .csv
    if wire.length > limits.maxBytes then .error (.byteLimit limits.maxBytes wire.length)
    else .ok wire

/-- Admit a complete wire within the byte and data-row caps, with exact header,
canonical present cells and declared nullability. Return the typed table and the
recovered SQLite storage values in the same supplied order. -/
def decode (limits : Limits) (descriptor : Descriptor) (wire : Silmaril.Formats.Csv.Bytes)
    (dialect : Dialect := .csv) : Except Error (Readback descriptor) :=
  if wire.length > limits.maxBytes then .error (.byteLimit limits.maxBytes wire.length)
  else do
    let table ← (Typed.Utf8.Bounded.decode limits.maxRows (csvSchema descriptor) codecs wire dialect).mapError fun
      | .csv cause => Error.csv cause
      | .rowLimit => Error.rowLimit limits.maxRows
    (ResultInterop.fromTable descriptor table).mapError Error.result |>.map (Readback.mk table)

end Silmaril.Formats.Sqlite.ResultInterop.Csv
