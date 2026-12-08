module

public import Silmaril.Formats.Feather.V1.Defs

@[expose] public section

/-! # Feather V1: one null-free PLAIN INT32 physical profile

This profile relates a framed legacy `FEA1` file to an ordered table of signed
32-bit rows. It covers exactly the layout written by Arrow 0.16's legacy
`TableWriter` (`feather.cc` at commit
`05b0e4d30b8d6d09b071d7393d1c592573eabc6b`) for null-free `int32` columns:

* the four header bytes after `FEA1` are zero padding;
* the table has at least one column, and every column is `int32` with PLAIN
  encoding, a null count of zero and `length = numRows`;
* column value buffers are contiguous from offset 8, in metadata column order.
  Each starts at an 8-byte aligned offset and has
  `totalBytes = paddedLength (4 * numRows)`. Its padding bytes are zero. The
  last buffer ends exactly at the metadata start, so every buffer lies between
  the header and the metadata;
* value `i` of a column is the little-endian two's-complement word at
  `offset + 4 * i` in the framed input.

The metadata AST is bound to the framed metadata bytes by the existing
`readTableMetadata` parser. No independent FlatBuffers relation exists yet.
The physical relation `Wire` is stated over the input bytes. It does not refer
to `readPlainInt32`. The bridge theorems in `Int32/Thms.lean` prove the checker
sound and complete for it.

Outside this profile, and rejected with a typed `ProfileError`: `utf8` and
dictionary columns, any column with nulls (validity bitmaps), zero-column
tables, nonzero header or buffer padding, buffers that are out of order,
overlapping, misaligned, or separated by gaps, and buffers that reach the
metadata. Files that Arrow's reader would accept with a loose `totalBytes` or
a non-canonical layout are not admitted. -/

namespace Silmaril.Formats.Feather.V1.Int32

open Silmaril

/-- Arrow 0.16 `kFeatherDefaultAlignment`. -/
def alignment : Nat := 8

/-- The first value buffer follows the `FEA1` magic and its four padding bytes. -/
def dataStart : Nat := 8

/-- `n` rounded up to the alignment, as written by `WritePadded`. -/
def paddedLength (n : Nat) : Nat := (n + 7) / 8 * 8

/-- Two's-complement reading of an unsigned 32-bit word. -/
def signed32 (word : Nat) : Int :=
  if word < 2 ^ 31 then (word : Int) else (word : Int) - 2 ^ 32

/-- The signed INT32 stored little-endian at `position`. -/
def int32At (input : KBytes) (position : Nat) : Int :=
  signed32 (input.read position 4)

/-- The ordered signed observation of a profile file. -/
structure Observation where
  fields : List String
  rows : List (List Int)
  deriving DecidableEq, Repr

/-- The `count` values stored from `start` onward, specified by index. -/
def columnValues (input : KBytes) (start count : Nat) : List Int :=
  (List.range count).map fun i => int32At input (start + 4 * i)

/-- Row `i` collects value `i` of every column, in column order. -/
def transpose (rows : Nat) (columns : List (List Int)) : List (List Int) :=
  (List.range rows).map fun i => columns.map fun column => column.getD i 0

/-- One column buffer at `start`, holding `values`. -/
structure ColumnWire (input : KBytes) (numRows start : Nat) (column : Column)
    (values : List Int) : Prop where
  type : column.values.type = .int32
  encoding : column.values.encoding = .plain
  nullFree : column.values.nullCount = 0
  length : column.values.length = numRows
  offset : column.values.offset = start
  aligned : start % alignment = 0
  totalBytes : column.values.totalBytes = paddedLength (4 * numRows)
  padding : ∀ i, 4 * numRows ≤ i → i < paddedLength (4 * numRows) →
    input.read (start + i) 1 = 0
  values : values = columnValues input start numRows

/-- Column buffers laid out contiguously from `cursor` up to `stop`. -/
inductive ColumnsWire (input : KBytes) (numRows : Nat) :
    Nat → List Column → List (List Int) → Nat → Prop
  | nil (cursor : Nat) : ColumnsWire input numRows cursor [] [] cursor
  | cons {cursor stop : Nat} {column : Column} {columns : List Column}
      {values : List Int} {rest : List (List Int)} :
      ColumnWire input numRows cursor column values →
      ColumnsWire input numRows (cursor + paddedLength (4 * numRows)) columns rest stop →
      ColumnsWire input numRows cursor (column :: columns) (values :: rest) stop

/-- The whole-file relation of the profile: framed bytes, bound metadata AST,
column buffers and the ordered signed observation. -/
structure Wire {input : KBytes} (framing : LegacyFraming input) (table : Table)
    (columns : List (List Int)) (observation : Observation) : Prop where
  metadata : readTableMetadata framing = .ok table
  headerPadding : input.read 4 4 = 0
  nonempty : table.columns ≠ []
  layout : ColumnsWire input table.numRows dataStart table.columns columns
    framing.metadataStart
  fields : observation.fields = table.columns.map Column.name
  rows : observation.rows = transpose table.numRows columns

/-- Typed reasons a framed file falls outside the profile. Column indices count
from zero in metadata order. -/
inductive ProfileError where
  | metadata (error : Error)
  | headerPadding
  | noColumns
  | unsupportedType (column : Nat) (type : ValueType)
  | unsupportedEncoding (column : Nat) (encoding : Encoding)
  | nulls (column count : Nat)
  | lengthMismatch (column length : Nat)
  | offsetMismatch (column offset : Nat)
  | totalBytesMismatch (column totalBytes : Nat)
  | outOfBounds (column : Nat)
  | padding (column : Nat)
  | trailingBytes (cursor : Nat)
  deriving DecidableEq, Repr

def ensure (condition : Bool) (error : ProfileError) : Except ProfileError Unit :=
  if condition then .ok () else .error error

/-- Sequential reader for `count` values from `position`. -/
def readValues (input : KBytes) : Nat → Nat → List Int
  | _, 0 => []
  | position, count + 1 => int32At input position :: readValues input (position + 4) count

def paddingZero (input : KBytes) (start count : Nat) : Bool :=
  (List.range (paddedLength (4 * count) - 4 * count)).all fun k =>
    input.read (start + 4 * count + k) 1 == 0

/-- Checks one column against the cursor. It confirms this column's buffer ends
at or before `limit` before reading this column's values; earlier columns have
already been read. -/
def checkColumn (input : KBytes) (limit numRows index cursor : Nat) (column : Column) :
    Except ProfileError (List Int) := do
  let array := column.values
  ensure (array.type == .int32) (.unsupportedType index array.type)
  ensure (array.encoding == .plain) (.unsupportedEncoding index array.encoding)
  ensure (array.nullCount == 0) (.nulls index array.nullCount)
  ensure (array.length == numRows) (.lengthMismatch index array.length)
  ensure (array.offset == cursor && cursor % alignment == 0)
    (.offsetMismatch index array.offset)
  ensure (array.totalBytes == paddedLength (4 * numRows))
    (.totalBytesMismatch index array.totalBytes)
  ensure (cursor + array.totalBytes ≤ limit) (.outOfBounds index)
  ensure (paddingZero input cursor numRows) (.padding index)
  return readValues input cursor numRows

def checkColumns (input : KBytes) (limit numRows : Nat) :
    Nat → Nat → List Column → Except ProfileError (List (List Int))
  | _, cursor, [] => if cursor = limit then .ok [] else .error (.trailingBytes cursor)
  | index, cursor, column :: columns => do
      let values ← checkColumn input limit numRows index cursor column
      let rest ← checkColumns input limit numRows (index + 1)
        (cursor + paddedLength (4 * numRows)) columns
      return values :: rest

/-- The profile checker. Its soundness and completeness for `Wire` are stated
in `Int32/Thms.lean`. -/
def readPlainInt32 {input : KBytes} (framing : LegacyFraming input) :
    Except ProfileError Observation := do
  let table ← (readTableMetadata framing).mapError .metadata
  ensure (input.read 4 4 == 0) .headerPadding
  ensure (!table.columns.isEmpty) .noColumns
  let columns ← checkColumns input framing.metadataStart table.numRows 0 dataStart
    table.columns
  return { fields := table.columns.map Column.name, rows := transpose table.numRows columns }

end Silmaril.Formats.Feather.V1.Int32
