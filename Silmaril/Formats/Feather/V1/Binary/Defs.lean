module

public import Silmaril.Formats.Feather.V1.Plain.Defs

@[expose] public section

/-! # Feather V1: BINARY columns, bytes to physical columns

This layer relates framed `FEA1` files to their physical `BINARY` columns
(code 12 in the pinned Arrow 0.16.0 `feather.fbs`). Like `V1.Fixed`, it does not
use a table carrier.

Arrow 0.16.0's `feather.cc` (commit `05b0e4d30b8d6d09b071d7393d1c592573eabc6b`)
writes and loads `UTF8` and `BINARY` through the same `is_binary_like`
branches of `WriteArray` and `LoadValues`, so this layer reuses the offset and
buffer layout of `V1.Plain`'s `utf8` columns:

* a validity bitmap of `paddedLength ((length + 7) / 8)` bytes, least
  significant bit first, is present exactly when `null_count > 0`, and
  `null_count` equals the number of null slots;
* `length + 1` little-endian 32-bit offsets follow in
  `paddedLength (4 * (length + 1))` bytes. They start at 0, never decrease, and
  stay below 2^31;
* the data follows in `paddedLength lastOffset` bytes;
* `total_bytes` is the sum of those padded parts, and the column buffers are
  contiguous from offset 8 up to the metadata. Padding bytes are not
  constrained.

A valid slot `i` holds the data bytes from offset `i` to offset `i + 1`,
exactly: there is no UTF-8 validation, so invalid UTF-8 and embedded NUL bytes
are kept, and an empty value is distinct from a null slot. Null slots are
`none`. Metadata is bound by `Metadata.MetadataAt`, so only the elided union
tag is admitted here.

The cross-format table carrier has no binary cells. The adapter boundary is
`utf8_adapter` in `Binary.Thms`: the nullable PLAIN profile's `utf8` cells are
exactly these byte cells, read through the shared offsets and then decoded
with `String.fromUTF8?`.

Not covered: columns of other types in the same file, `LARGE_BINARY` (64-bit
offsets), dictionary encoding, and checks on padding bytes. -/

namespace Silmaril.Formats.Feather.V1.Binary

open Silmaril Silmaril.Formats.Arrow
open Silmaril.Formats.Feather.V1.Int32 (dataStart)

/-- The data bytes of slot `index`, between its two offsets. -/
def bytesAt (input : KBytes) (array : PrimitiveArray) (start index : Nat) : ByteArray :=
  let lo := Plain.offsetAt input array start index
  let hi := Plain.offsetAt input array start (index + 1)
  (input.slice (Plain.dataStartOf array start + lo) (hi - lo)).toByteArray

def cellAt (input : KBytes) (array : PrimitiveArray) (start index : Nat) : Option ByteArray :=
  if Plain.validAt input array start index then some (bytesAt input array start index) else none

/-- The offset obligations of one variable-width column: those of
`Plain.Utf8Wire` without the text obligation. -/
structure OffsetsWire (input : KBytes) (array : PrimitiveArray) (start : Nat) : Prop where
  first : Plain.offsetAt input array start 0 = 0
  signed : ∀ index, index ≤ array.length → Plain.offsetAt input array start index < 2 ^ 31
  monotone : ∀ index, index < array.length →
    Plain.offsetAt input array start index ≤ Plain.offsetAt input array start (index + 1)

structure ColumnWire (input : KBytes) (numRows start : Nat) (column : Column)
    (cells : List (Option ByteArray)) : Prop where
  binary : column.values.type = .binary
  encoding : column.values.encoding = .plain
  length : column.values.length = numRows
  offset : column.values.offset = start
  aligned : start % 8 = 0
  totalBytes : column.values.totalBytes = Plain.totalBytesOf input column.values start
  offsets : OffsetsWire input column.values start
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

/-- One physical `BINARY` column: its name and its cells in row order. -/
structure PhysicalColumn where
  name : String
  cells : List (Option ByteArray)
  deriving DecidableEq

def physical (columns : List Column) (cells : List (List (Option ByteArray))) :
    List PhysicalColumn :=
  (columns.zip cells).map fun pair => ⟨pair.1.name, pair.2⟩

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
  | trailingBytes (cursor : Nat)
  deriving DecidableEq, Repr

def ensure (condition : Prop) [Decidable condition] (error : ProfileError) :
    Except ProfileError Unit :=
  if condition then .ok () else .error error

def checkOffsets (input : KBytes) (array : PrimitiveArray) (start index : Nat) :
    Except ProfileError Unit :=
  ensure (Plain.offsetAt input array start 0 = 0 ∧
    ((List.range (array.length + 1)).all fun i => Plain.offsetAt input array start i < 2 ^ 31) ∧
    ((List.range array.length).all fun i =>
      Plain.offsetAt input array start i ≤ Plain.offsetAt input array start (i + 1)))
    (.offsets index)

def checkColumn (input : KBytes) (numRows index cursor : Nat) (column : Column) :
    Except ProfileError (List (Option ByteArray)) := do
  let array := column.values
  ensure (array.type = .binary ∧ array.encoding = .plain ∧ array.length = numRows ∧
    array.offset = cursor ∧ cursor % 8 = 0 ∧
    array.totalBytes = Plain.totalBytesOf input array cursor ∧
    array.nullCount =
      ((List.range numRows).filter fun i => !Plain.validAt input array cursor i).length)
    (.column index)
  checkOffsets input array cursor index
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
