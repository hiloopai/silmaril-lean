module

public import Silmaril.Formats.Feather.V1.Plain.Defs

@[expose] public section

/-! # Feather V1: fixed-width columns, bytes to physical columns

This layer relates framed `FEA1` files to their physical columns. It does not
use a table carrier. Each column is PLAIN and has one of these types from the
pinned Arrow 0.16.0 `feather.fbs`:

* `INT8`, `INT16`, `INT32`, `INT64` (codes 1–4);
* `UINT8`, `UINT16`, `UINT32`, `UINT64` (codes 5–8);
* `FLOAT` and `DOUBLE` (codes 9 and 10), width 4 and 8;
* `BOOL` (code 0, the FlatBuffers default, so the type field may be elided).

`BOOL` values are bit-packed. After the validity bitmap, if any, comes a
separate values bitmap of `paddedLength ((length + 7) / 8)` bytes, and slot
`i` is bit `i % 8` of byte `i / 8`. The value bits of null slots are not
constrained.

For the other types, with width `w`, in the layout of the `feather.cc` writer:

* a validity bitmap of `paddedLength ((length + 7) / 8)` bytes, least
  significant bit first, is present exactly when `null_count > 0`, and
  `null_count` equals the number of null slots;
* the values occupy `paddedLength (w * length)` bytes. Value `i` is the `w`
  bytes at `w * i`, read little-endian;
* `total_bytes` is the bitmap plus the padded values, and the column buffers
  are contiguous from offset 8 up to the metadata. Padding bytes are not
  constrained.

Each valid slot is a `Scalar`:

* integers: Lean's own `Int8`–`Int64` or `UInt8`–`UInt64`, built with `ofNat`
  from the little-endian word, so signed types are two's complement;
* `FLOAT` and `DOUBLE`: the exact IEEE 754 bit pattern as a `UInt32` or
  `UInt64`, so NaN payloads and the sign of zero are not normalized.
  `Float32.ofBits` and `Float.ofBits` give the Lean floats;
* `BOOL`: a `Bool`.

Null slots are `none`. Metadata is bound by
`Metadata.MetadataAt`, so only the elided union tag is admitted here.

The cross-format table carrier sits behind an adapter: `Scalar.toArrowValue`
sends `int32` to the shared `Arrow.Value` and leaves the other types
unmapped, until the shared carrier is extended. -/

namespace Silmaril.Formats.Feather.V1.Fixed

open Silmaril Silmaril.Formats.Arrow
open Silmaril.Formats.Feather.V1.Int32 (paddedLength dataStart)

inductive Scalar where
  | int8 (value : Int8)
  | int16 (value : Int16)
  | int32 (value : Int32)
  | int64 (value : Int64)
  | uint8 (value : UInt8)
  | uint16 (value : UInt16)
  | uint32 (value : UInt32)
  | uint64 (value : UInt64)
  | bool (value : Bool)
  /-- The IEEE 754 binary32 bit pattern, kept exactly: NaN payloads and the
  sign of zero are not normalized. -/
  | float32 (bits : UInt32)
  /-- The IEEE 754 binary64 bit pattern, kept exactly. -/
  | float64 (bits : UInt64)
  deriving DecidableEq, Repr

/-- The Lean `Float32` with these bits. -/
def Scalar.toFloat32? : Scalar → Option Float32
  | .float32 bits => some (Float32.ofBits bits)
  | _ => none

/-- The Lean `Float` (binary64) with these bits. -/
def Scalar.toFloat? : Scalar → Option Float
  | .float64 bits => some (Float.ofBits bits)
  | _ => none

/-- The scalar a fixed-width type gives to a little-endian word. -/
def scalarOf : ValueType → Nat → Option Scalar
  | .int8, word => some (.int8 (Int8.ofNat word))
  | .int16, word => some (.int16 (Int16.ofNat word))
  | .int32, word => some (.int32 (Int32.ofNat word))
  | .int64, word => some (.int64 (Int64.ofNat word))
  | .uint8, word => some (.uint8 (UInt8.ofNat word))
  | .uint16, word => some (.uint16 (UInt16.ofNat word))
  | .uint32, word => some (.uint32 (UInt32.ofNat word))
  | .uint64, word => some (.uint64 (UInt64.ofNat word))
  | .float32, word => some (.float32 (UInt32.ofNat word))
  | .float64, word => some (.float64 (UInt64.ofNat word))
  | .bool, word => some (.bool (word % 2 == 1))
  | .utf8, _ | .binary, _ | .largeUtf8, _ | .largeBinary, _ => none

/-- The types of this layer: every modelled type except the variable-width
`utf8`, `binary`, `largeUtf8` and `largeBinary`. -/
def fixedWidth : ValueType → Bool
  | .utf8 | .binary | .largeUtf8 | .largeBinary => false
  | _ => true

/-- For `bool`, the value bit of slot `index`: bit `index % 8` of byte
`index / 8` of the values bitmap, which follows the validity bitmap. -/
def boolBit (input : KBytes) (array : PrimitiveArray) (start index : Nat) : Nat :=
  if (input.read (start + Plain.bitmapLength array + index / 8) 1).testBit (index % 8) then 1
  else 0

def wordAt (input : KBytes) (array : PrimitiveArray) (start index : Nat) : Nat :=
  input.read (start + Plain.bitmapLength array + Plain.intWidth array.type * index)
    (Plain.intWidth array.type)

def cellAt (input : KBytes) (array : PrimitiveArray) (start index : Nat) : Option Scalar :=
  if Plain.validAt input array start index then
    match array.type with
    | .bool => scalarOf .bool (boolBit input array start index)
    | type => scalarOf type (wordAt input array start index)
  else none

structure ColumnWire (input : KBytes) (numRows start : Nat) (column : Column)
    (cells : List (Option Scalar)) : Prop where
  fixed : fixedWidth column.values.type = true
  encoding : column.values.encoding = .plain
  length : column.values.length = numRows
  offset : column.values.offset = start
  aligned : start % 8 = 0
  totalBytes : column.values.totalBytes = Plain.totalBytesOf input column.values start
  nullCount : column.values.nullCount =
    ((List.range numRows).filter fun index => !Plain.validAt input column.values start index).length
  cells : cells = (List.range numRows).map (cellAt input column.values start)

inductive ColumnsWire (input : KBytes) (numRows : Nat) :
    Nat → List Column → List (List (Option Scalar)) → Nat → Prop
  | nil (cursor : Nat) : ColumnsWire input numRows cursor [] [] cursor
  | cons {cursor stop : Nat} {column : Column} {columns : List Column}
      {cells : List (Option Scalar)} {rest : List (List (Option Scalar))} :
      ColumnWire input numRows cursor column cells →
      ColumnsWire input numRows (cursor + column.values.totalBytes) columns rest stop →
      ColumnsWire input numRows cursor (column :: columns) (cells :: rest) stop

/-- One physical column: its name, its legacy type and its cells in row
order. -/
structure PhysicalColumn where
  name : String
  type : ValueType
  cells : List (Option Scalar)
  deriving DecidableEq, Repr

def physical (columns : List Column) (cells : List (List (Option Scalar))) :
    List PhysicalColumn :=
  (columns.zip cells).map fun pair => ⟨pair.1.name, pair.1.values.type, pair.2⟩

/-- The whole-file relation: metadata, layout and the physical columns. -/
structure Wire {input : KBytes} (framing : LegacyFraming input) (table : Table)
    (cells : List (List (Option Scalar))) (observation : List PhysicalColumn) : Prop where
  metadata : Metadata.MetadataAt framing table
  headerPadding : input.read 4 4 = 0
  layout : ColumnsWire input table.numRows dataStart table.columns cells framing.metadataStart
  observed : observation = physical table.columns cells

/-- The adapter boundary to the shared table carrier. Only `int32` has an
`Arrow.Value` today. -/
def Scalar.toArrowValue : Scalar → Option Value
  | .int32 value => some (.int32 value)
  | _ => none

/-! ## A checker -/

inductive ProfileError where
  | metadata (error : Error)
  | headerPadding
  | column (index : Nat)
  | trailingBytes (cursor : Nat)
  deriving DecidableEq, Repr

def ensure (condition : Prop) [Decidable condition] (error : ProfileError) :
    Except ProfileError Unit :=
  if condition then .ok () else .error error

def checkColumn (input : KBytes) (numRows index cursor : Nat) (column : Column) :
    Except ProfileError (List (Option Scalar)) := do
  let array := column.values
  ensure (fixedWidth array.type = true ∧ array.encoding = .plain ∧ array.length = numRows ∧
    array.offset = cursor ∧ cursor % 8 = 0 ∧
    array.totalBytes = Plain.totalBytesOf input array cursor ∧
    array.nullCount =
      ((List.range numRows).filter fun i => !Plain.validAt input array cursor i).length)
    (.column index)
  return (List.range numRows).map (cellAt input array cursor)

def checkColumns (input : KBytes) (limit numRows : Nat) :
    Nat → Nat → List Column → Except ProfileError (List (List (Option Scalar)))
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

end Silmaril.Formats.Feather.V1.Fixed
