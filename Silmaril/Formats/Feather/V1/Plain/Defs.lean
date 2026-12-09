module

public import Silmaril.Formats.Feather.V1.Int32.Defs
public import Silmaril.Formats.Feather.V2.Defs

@[expose] public section

/-! # Feather V1: nullable PLAIN Int32 and Utf8 columns

This profile relates a framed legacy `FEA1` file to the shared ordered table
carrier `V2.FlatTable`. It covers PLAIN `int32` and `utf8` columns, with or
without nulls, in the layout written by Arrow 0.16's legacy `TableWriter`
(`feather.cc` at commit `05b0e4d30b8d6d09b071d7393d1c592573eabc6b`):

* the header bytes 4–7 are zero, and the metadata is bound by
  `Metadata.MetadataAt`;
* column buffers are contiguous from offset 8, in metadata column order. Each
  starts on an 8-byte boundary, and the last ends exactly at the metadata
  start;
* a column with `null_count > 0` starts with a validity bitmap of
  `paddedLength ((length + 7) / 8)` bytes, least significant bit first, and
  its `null_count` equals the number of null slots. A column with
  `null_count = 0` has no bitmap, and all its slots are valid;
* `int32` values follow in `paddedLength (4 * length)` bytes;
* `utf8` offsets follow in `paddedLength (4 * (length + 1))` bytes. They start
  at 0, never decrease, and stay below 2^31. The data follows in
  `paddedLength lastOffset` bytes, and every valid slot must hold valid UTF-8;
* `total_bytes` is the sum of those padded parts.

Columns become nullable Arrow fields, and rows are the transpose of the
columns.

Not covered: dictionary encoding, types other than `int32` and `utf8`,
non-canonical layouts, and checks on padding bytes. -/

namespace Silmaril.Formats.Feather.V1.Plain

open Silmaril Silmaril.Formats.Arrow
open Silmaril.Formats.Feather.V1.Int32 (paddedLength dataStart)

def bitmapLength (array : PrimitiveArray) : Nat :=
  if array.nullCount = 0 then 0 else paddedLength ((array.length + 7) / 8)

def validAt (input : KBytes) (array : PrimitiveArray) (start index : Nat) : Bool :=
  if array.nullCount = 0 then true else (input.read (start + index / 8) 1).testBit (index % 8)

def int32Cell (input : KBytes) (array : PrimitiveArray) (start index : Nat) : Option Value :=
  if validAt input array start index then
    some (.int32 (Int32.ofNat (input.read (start + bitmapLength array + 4 * index) 4)))
  else none

def offsetsStart (array : PrimitiveArray) (start : Nat) : Nat := start + bitmapLength array

/-- Offset `index` of a variable-width column whose offsets are `width` bytes
wide, read little-endian as an unsigned word of `8 * width` bits. The 32-bit
(`utf8`, `binary`) and 64-bit (`largeUtf8`, `largeBinary`) layouts share it. -/
def offsetWordAt (width : Nat) (input : KBytes) (array : PrimitiveArray) (start index : Nat) :
    Nat :=
  input.read (offsetsStart array start + width * index) width

/-- Where the data of a variable-width column with `width`-byte offsets starts:
after `length + 1` offsets, padded. -/
def dataStartAt (width : Nat) (array : PrimitiveArray) (start : Nat) : Nat :=
  offsetsStart array start + paddedLength (width * (array.length + 1))

/-- The padded size of a variable-width array with `width`-byte offsets:
bitmap, offsets, then data up to the last offset. -/
def variableBytes (width : Nat) (input : KBytes) (array : PrimitiveArray) (start : Nat) : Nat :=
  bitmapLength array + paddedLength (width * (array.length + 1)) +
    paddedLength (offsetWordAt width input array start array.length)

/-- The 32-bit offsets of `utf8` (and `binary`) columns. -/
def offsetAt (input : KBytes) (array : PrimitiveArray) (start index : Nat) : Nat :=
  offsetWordAt 4 input array start index

def dataStartOf (array : PrimitiveArray) (start : Nat) : Nat := dataStartAt 4 array start

def utf8Text (input : KBytes) (array : PrimitiveArray) (start index : Nat) : Option String :=
  let lo := offsetAt input array start index
  let hi := offsetAt input array start (index + 1)
  String.fromUTF8? (input.slice (dataStartOf array start + lo) (hi - lo)).toByteArray

def utf8Cell (input : KBytes) (array : PrimitiveArray) (start index : Nat) : Option Value :=
  if validAt input array start index then (utf8Text input array start index).map .utf8 else none

/-- The byte width of a fixed-width type. `bool` is bit-packed and `utf8`,
`binary`, `largeUtf8` and `largeBinary` are variable-width; they have width 0
here. -/
def intWidth : ValueType → Nat
  | .int8 | .uint8 => 1
  | .int16 | .uint16 => 2
  | .int32 | .uint32 | .float32 => 4
  | .int64 | .uint64 | .float64 => 8
  | .utf8 | .binary | .largeUtf8 | .largeBinary | .bool => 0

/-- The types this profile admits as PLAIN columns. The shared carrier has
cells only for `int32` and `utf8`; `int8`, `int16` and `int64` occur only as
CATEGORY indices (`V1.Category`). -/
def admitted : ValueType → Bool
  | .int32 | .utf8 => true
  | _ => false

/-- The table field type of an admitted column. It is only used for admitted
types; the other integer types have no carrier cells. -/
def fieldType : ValueType → FieldType
  | .utf8 => .utf8
  | _ => .int32

/-- The padded size of a PLAIN array: bitmap, then fixed-width values or
variable-width offsets and data. `feather.cc` writes and loads `utf8` and
`binary` through its `is_binary_like` branches with 32-bit offsets, and
`largeUtf8` and `largeBinary` through its `is_large_binary_like` branches with
64-bit offsets. -/
def totalBytesOf (input : KBytes) (array : PrimitiveArray) (start : Nat) : Nat :=
  match array.type with
  | .utf8 | .binary => variableBytes 4 input array start
  | .largeUtf8 | .largeBinary => variableBytes 8 input array start
  | .bool => bitmapLength array + paddedLength ((array.length + 7) / 8)
  | type => bitmapLength array + paddedLength (intWidth type * array.length)

def cellAt (input : KBytes) (array : PrimitiveArray) (start index : Nat) : Option Value :=
  match array.type with
  | .int32 => int32Cell input array start index
  | .utf8 => utf8Cell input array start index
  | _ => none

/-- The `utf8` offset and text obligations of one column. -/
structure Utf8Wire (input : KBytes) (array : PrimitiveArray) (start : Nat) : Prop where
  first : offsetAt input array start 0 = 0
  signed : ∀ index, index ≤ array.length → offsetAt input array start index < 2 ^ 31
  monotone : ∀ index, index < array.length →
    offsetAt input array start index ≤ offsetAt input array start (index + 1)
  text : ∀ index, index < array.length → validAt input array start index = true →
    (utf8Text input array start index).isSome = true

/-- One column buffer at `start`, holding `cells`. -/
structure ColumnWire (input : KBytes) (numRows start : Nat) (column : Column)
    (cells : List (Option Value)) : Prop where
  admittedType : admitted column.values.type = true
  encoding : column.values.encoding = .plain
  length : column.values.length = numRows
  offset : column.values.offset = start
  aligned : start % 8 = 0
  totalBytes : column.values.totalBytes = totalBytesOf input column.values start
  utf8 : column.values.type = .utf8 → Utf8Wire input column.values start
  cells : cells = (List.range numRows).map (cellAt input column.values start)
  nullCount : column.values.nullCount =
    ((List.range numRows).filter fun index => !validAt input column.values start index).length

inductive ColumnsWire (input : KBytes) (numRows : Nat) :
    Nat → List Column → List (List (Option Value)) → Nat → Prop
  | nil (cursor : Nat) : ColumnsWire input numRows cursor [] [] cursor
  | cons {cursor stop : Nat} {column : Column} {columns : List Column}
      {cells : List (Option Value)} {rest : List (List (Option Value))} :
      ColumnWire input numRows cursor column cells →
      ColumnsWire input numRows (cursor + column.values.totalBytes) columns rest stop →
      ColumnsWire input numRows cursor (column :: columns) (cells :: rest) stop

def fieldOf (column : Column) : Field := ⟨column.name, true, fieldType column.values.type⟩

/-- The whole-file relation of the profile. -/
structure Wire {input : KBytes} (framing : LegacyFraming input) (table : Table)
    (columns : List (List (Option Value))) (observation : V2.FlatTable) : Prop where
  metadata : Metadata.MetadataAt framing table
  headerPadding : input.read 4 4 = 0
  layout : ColumnsWire input table.numRows dataStart table.columns columns framing.metadataStart
  fields : observation.fields = table.columns.map fieldOf
  rows : observation.rows = Body.rowsOfColumns table.numRows columns

/-! ## A checker -/

inductive ProfileError where
  | metadata (error : Error)
  | headerPadding
  | unsupportedType (column : Nat)
  | unsupportedEncoding (column : Nat)
  | length (column : Nat)
  | offset (column : Nat)
  | totalBytes (column : Nat)
  | offsets (column : Nat)
  | text (column : Nat)
  | nullCount (column : Nat)
  | trailingBytes (cursor : Nat)
  deriving DecidableEq, Repr

def ensure (condition : Prop) [Decidable condition] (error : ProfileError) :
    Except ProfileError Unit :=
  if condition then .ok () else .error error

def checkUtf8 (input : KBytes) (array : PrimitiveArray) (start index : Nat) :
    Except ProfileError Unit := do
  ensure (offsetAt input array start 0 = 0) (.offsets index)
  ensure ((List.range (array.length + 1)).all fun i => offsetAt input array start i < 2 ^ 31)
    (.offsets index)
  ensure ((List.range array.length).all fun i =>
    offsetAt input array start i ≤ offsetAt input array start (i + 1)) (.offsets index)
  ensure ((List.range array.length).all fun i =>
    !validAt input array start i || (utf8Text input array start i).isSome) (.text index)

def checkText (input : KBytes) (array : PrimitiveArray) (start index : Nat) :
    Except ProfileError Unit :=
  if array.type = .utf8 then checkUtf8 input array start index else .ok ()

def checkColumn (input : KBytes) (numRows index cursor : Nat) (column : Column) :
    Except ProfileError (List (Option Value)) := do
  let array := column.values
  ensure (admitted array.type = true) (.unsupportedType index)
  ensure (array.encoding = .plain) (.unsupportedEncoding index)
  ensure (array.length = numRows) (.length index)
  ensure (array.offset = cursor ∧ cursor % 8 = 0) (.offset index)
  ensure (array.totalBytes = totalBytesOf input array cursor) (.totalBytes index)
  checkText input array cursor index
  ensure (array.nullCount =
    ((List.range numRows).filter fun i => !validAt input array cursor i).length) (.nullCount index)
  return (List.range numRows).map (cellAt input array cursor)

def checkColumns (input : KBytes) (limit numRows : Nat) :
    Nat → Nat → List Column → Except ProfileError (List (List (Option Value)))
  | _, cursor, [] => if cursor = limit then .ok [] else .error (.trailingBytes cursor)
  | index, cursor, column :: columns => do
    let cells ← checkColumn input numRows index cursor column
    let rest ← checkColumns input limit numRows (index + 1) (cursor + column.values.totalBytes)
      columns
    return cells :: rest

def readPlain {input : KBytes} (framing : LegacyFraming input) :
    Except ProfileError V2.FlatTable := do
  let table ← (readTableMetadata framing).mapError .metadata
  ensure (input.read 4 4 = 0) .headerPadding
  let columns ← checkColumns input framing.metadataStart table.numRows 0 dataStart table.columns
  return ⟨table.columns.map fieldOf, Body.rowsOfColumns table.numRows columns⟩

end Silmaril.Formats.Feather.V1.Plain
