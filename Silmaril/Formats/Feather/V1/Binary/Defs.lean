module

public import Silmaril.Formats.Feather.V1.Plain.Defs

@[expose] public section

/-! # Feather V1: variable-width columns, bytes to physical columns

This layer relates framed `FEA1` files to their physical variable-width
columns: `UTF8` (11), `BINARY` (12), `LARGE_UTF8` (17) and `LARGE_BINARY` (18)
in the pinned Arrow 0.16.0 `feather.fbs`. Like `V1.Fixed`, it does not use a
table carrier.

Arrow 0.16.0's `feather.cc` (commit `05b0e4d30b8d6d09b071d7393d1c592573eabc6b`)
writes all four through one template, `WriteBinaryArray`, instantiated at the
array's `offset_type`. `LoadValues` reads them back in one branch per offset
width: `is_binary_like` with `int32_t` offsets and `is_large_binary_like` with
`int64_t` offsets. This layer is likewise indexed by the offset width `w`
(`offsetWidth`: 4 or 8) and reuses `V1.Plain`'s offset and buffer layout:

* a validity bitmap of `paddedLength ((length + 7) / 8)` bytes, least
  significant bit first, is present exactly when `null_count > 0`, and
  `null_count` equals the number of null slots;
* `length + 1` little-endian `w`-byte offsets follow in
  `paddedLength (w * (length + 1))` bytes. They are signed in the source, and
  here they start at 0, never decrease, and stay below `2^(8w - 1)`, so none is
  negative. They are read at their full width: a 64-bit offset is never
  truncated to 32 bits;
* the data follows in `paddedLength lastOffset` bytes;
* `total_bytes` is the sum of those padded parts, and the column buffers are
  contiguous from offset 8 up to the metadata. Padding bytes are not
  constrained.

A valid slot `i` holds the data bytes from offset `i` to offset `i + 1`,
exactly. For `BINARY` and `LARGE_BINARY` there is no UTF-8 validation, so
invalid UTF-8 and embedded NUL bytes are kept. For `UTF8` and `LARGE_UTF8`
every valid slot must also decode with `String.fromUTF8?`. An empty value is
distinct from a null slot, which is `none`. Metadata is bound by
`Metadata.MetadataAt`, so only the elided union tag is admitted here.

The 64-bit offsets do not lift the 32-bit limits of the V1 container: the
metadata length trailer is a `uint32` and the metadata is a FlatBuffer with
32-bit `uoffset`s (`LegacyFraming`, `Metadata.MetadataAt`). The column fields
`offset`, `length`, `null_count` and `total_bytes` are `long` and are read as
non-negative 64-bit values, so a column's data may extend past 4 GiB.

The cross-format table carrier has no binary cells. The adapter boundary is
`utf8_adapter` in `Binary.Thms`: the nullable PLAIN profile's `utf8` cells are
exactly these byte cells, read through the shared offsets and then decoded
with `String.fromUTF8?`.

Not covered: columns of fixed-width types in the same file (`V1.Physical`
relates mixed files), dictionary encoding, and checks on padding bytes. -/

namespace Silmaril.Formats.Feather.V1.Binary

open Silmaril Silmaril.Formats.Arrow
open Silmaril.Formats.Feather.V1.Int32 (dataStart)

/-- The offset width in bytes of a variable-width type: 4 for `int32_t`
offsets, 8 for `int64_t` offsets, and 0 for the fixed-width types. -/
def offsetWidth : ValueType → Nat
  | .utf8 | .binary => 4
  | .largeUtf8 | .largeBinary => 8
  | _ => 0

/-- The types of this layer. -/
def variableWidth (type : ValueType) : Bool := offsetWidth type != 0

/-- The variable-width types whose valid slots must be UTF-8. -/
def textual : ValueType → Bool
  | .utf8 | .largeUtf8 => true
  | _ => false

def offsetAt (input : KBytes) (array : PrimitiveArray) (start index : Nat) : Nat :=
  Plain.offsetWordAt (offsetWidth array.type) input array start index

/-- The data bytes of slot `index`, between its two offsets. -/
def bytesAt (input : KBytes) (array : PrimitiveArray) (start index : Nat) : ByteArray :=
  let lo := offsetAt input array start index
  let hi := offsetAt input array start (index + 1)
  (input.slice (Plain.dataStartAt (offsetWidth array.type) array start + lo) (hi - lo)).toByteArray

def cellAt (input : KBytes) (array : PrimitiveArray) (start index : Nat) : Option ByteArray :=
  if Plain.validAt input array start index then some (bytesAt input array start index) else none

/-- The offset obligations of one variable-width column. For 32-bit offsets
these are those of `Plain.Utf8Wire` without its text obligation. -/
structure OffsetsWire (input : KBytes) (array : PrimitiveArray) (start : Nat) : Prop where
  first : offsetAt input array start 0 = 0
  signed : ∀ index, index ≤ array.length →
    offsetAt input array start index < 2 ^ (8 * offsetWidth array.type - 1)
  monotone : ∀ index, index < array.length →
    offsetAt input array start index ≤ offsetAt input array start (index + 1)

/-- The text obligation of `utf8` and `largeUtf8` columns. -/
def TextWire (input : KBytes) (array : PrimitiveArray) (start : Nat) : Prop :=
  textual array.type = true → ∀ index, index < array.length →
    Plain.validAt input array start index = true →
      (String.fromUTF8? (bytesAt input array start index)).isSome = true

structure ColumnWire (input : KBytes) (numRows start : Nat) (column : Column)
    (cells : List (Option ByteArray)) : Prop where
  variableType : variableWidth column.values.type = true
  encoding : column.values.encoding = .plain
  length : column.values.length = numRows
  offset : column.values.offset = start
  aligned : start % 8 = 0
  totalBytes : column.values.totalBytes = Plain.totalBytesOf input column.values start
  offsets : OffsetsWire input column.values start
  text : TextWire input column.values start
  nullCount : column.values.nullCount =
    ((List.range numRows).filter fun index => !Plain.validAt input column.values start index).length
  cells : cells = (List.range numRows).map (cellAt input column.values start)

inductive ColumnsWire (input : KBytes) (numRows : Nat) :
    Nat → List Column → List (List (Option ByteArray)) → Nat → Prop
  | nil (cursor : Nat) : ColumnsWire input numRows cursor [] [] cursor
  | cons {cursor stop : Nat} {column : Column} {columns : List Column}
      {cells : List (Option ByteArray)} {rest : List (List (Option ByteArray))} :
      ColumnWire input numRows cursor column cells →
      ColumnsWire input numRows (cursor + column.values.totalBytes) columns rest stop →
      ColumnsWire input numRows cursor (column :: columns) (cells :: rest) stop

/-- One physical variable-width column: its name, its legacy type and its
cells in row order. -/
structure PhysicalColumn where
  name : String
  type : ValueType
  cells : List (Option ByteArray)
  deriving DecidableEq

def physical (columns : List Column) (cells : List (List (Option ByteArray))) :
    List PhysicalColumn :=
  (columns.zip cells).map fun pair => ⟨pair.1.name, pair.1.values.type, pair.2⟩

/-- The whole-file relation: metadata, layout and the physical columns. -/
structure Wire {input : KBytes} (framing : LegacyFraming input) (table : Table)
    (cells : List (List (Option ByteArray))) (observation : List PhysicalColumn) : Prop where
  metadata : Metadata.MetadataAt framing table
  headerPadding : input.read 4 4 = 0
  layout : ColumnsWire input table.numRows dataStart table.columns cells framing.metadataStart
  observed : observation = physical table.columns cells

/-! ## A checker -/

inductive ProfileError where
  | metadata (error : Error)
  | headerPadding
  | column (index : Nat)
  | offsets (index : Nat)
  | signedOffset (index : Nat)
  | text (index : Nat)
  | trailingBytes (cursor : Nat)
  deriving DecidableEq, Repr

def ensure (condition : Prop) [Decidable condition] (error : ProfileError) :
    Except ProfileError Unit :=
  if condition then .ok () else .error error

def checkOffsets (input : KBytes) (array : PrimitiveArray) (start index : Nat) :
    Except ProfileError Unit := do
  ensure ((List.range (array.length + 1)).all fun i =>
      offsetAt input array start i < 2 ^ (8 * offsetWidth array.type - 1))
    (.signedOffset index)
  ensure (offsetAt input array start 0 = 0 ∧
    ((List.range array.length).all fun i =>
      offsetAt input array start i ≤ offsetAt input array start (i + 1)))
    (.offsets index)

def checkText (input : KBytes) (array : PrimitiveArray) (start index : Nat) :
    Except ProfileError Unit :=
  ensure (textual array.type = true → (List.range array.length).all fun i =>
      !Plain.validAt input array start i ||
        (String.fromUTF8? (bytesAt input array start i)).isSome)
    (.text index)

def checkColumn (input : KBytes) (numRows index cursor : Nat) (column : Column) :
    Except ProfileError (List (Option ByteArray)) := do
  let array := column.values
  ensure (variableWidth array.type = true ∧ array.encoding = .plain ∧ array.length = numRows ∧
    array.offset = cursor ∧ cursor % 8 = 0 ∧
    array.totalBytes = Plain.totalBytesOf input array cursor ∧
    array.nullCount =
      ((List.range numRows).filter fun i => !Plain.validAt input array cursor i).length)
    (.column index)
  checkOffsets input array cursor index
  checkText input array cursor index
  return (List.range numRows).map (cellAt input array cursor)

def checkColumns (input : KBytes) (limit numRows : Nat) :
    Nat → Nat → List Column → Except ProfileError (List (List (Option ByteArray)))
  | _, cursor, [] => if cursor = limit then .ok [] else .error (.trailingBytes cursor)
  | index, cursor, column :: columns => do
    let cells ← checkColumn input numRows index cursor column
    let rest ← checkColumns input limit numRows (index + 1) (cursor + column.values.totalBytes)
      columns
    return cells :: rest

def readFile {input : KBytes} (framing : LegacyFraming input) :
    Except ProfileError (List PhysicalColumn) := do
  let table ← (readTableMetadata framing).mapError .metadata
  ensure (input.read 4 4 = 0) .headerPadding
  let cells ← checkColumns input framing.metadataStart table.numRows 0 dataStart table.columns
  return physical table.columns cells

end Silmaril.Formats.Feather.V1.Binary
