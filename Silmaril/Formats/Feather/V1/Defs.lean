module

public import Silmaril.Prelude.Bytes.Defs
import Init.Omega

@[expose] public section

/-! Feather V1 is a separate legacy dialect.

This first V1 slice records only bounded FEA1 framing and the legacy CTable,
Column, and PrimitiveArray metadata AST. The metadata parser binds that AST to
the exact framed bytes. Primitive array decoding and table validity are
follow-up profiles. -/

namespace Silmaril.Formats.Feather.V1

public structure AbstractTable where
  fields : List String
  rows : List (List (Option (List UInt8)))
  deriving DecidableEq, Repr

/-- The legacy `Type` values this dialect models: `BOOL` (0), the signed
integers `INT8` (1), `INT16` (2), `INT32` (3) and `INT64` (4), the unsigned
integers `UINT8` (5), `UINT16` (6), `UINT32` (7) and `UINT64` (8), `FLOAT` (9),
`DOUBLE` (10), `UTF8` (11), `BINARY` (12), `LARGE_UTF8` (17) and
`LARGE_BINARY` (18). The other IDL types are not modelled. -/
public inductive ValueType where
  | int32
  | utf8
  | int8
  | int16
  | int64
  | uint8
  | uint16
  | uint32
  | uint64
  | bool
  | float32
  | float64
  | binary
  | largeUtf8
  | largeBinary
  deriving DecidableEq, Repr

public inductive Encoding where
  | plain
  | dictionary
  deriving DecidableEq, Repr

/- These fields are the corresponding CTable/Column/PrimitiveArray fields in
   the pinned legacy Feather IDL. `offset` is the absolute file offset used
   by the reference writer. -/
public structure PrimitiveArray where
  type : ValueType
  encoding : Encoding
  offset : Nat
  length : Nat
  nullCount : Nat
  totalBytes : Nat
  deriving DecidableEq, Repr

public structure Column where
  name : String
  values : PrimitiveArray
  userMetadata : String
  deriving DecidableEq, Repr

public structure Table where
  description : String
  numRows : Nat
  columns : List Column
  version : Nat
  metadata : String
  deriving DecidableEq, Repr

/- Arrow 0.16's legacy FEA1 writer emits CTable.version = 2. This is a
   metadata version and does not identify the IPC Feather V2 container. -/
public def metadataVersion : Nat := 2

public def magic : Nat := 0x31414546

public structure MetadataAst where
  table : Table
  deriving DecidableEq, Repr

public inductive Error where
  | malformed
  | unsupportedVersion (value : Nat)
  | unsupportedFields (count : Nat)
  | unsupportedUnion (index : Nat)
  | unsupportedType (value : Nat)
  | unsupportedEncoding (value : Nat)
  deriving DecidableEq, Repr

/- The bounded carrier for this structural judgment includes the exact
   metadata window selected by the trailer. No parser is applied to it. -/
public structure LegacyFraming (input : KBytes) where
  metadataStart : Nat
  metadataLength : Nat
  metadataBytes : KBytes
  minimumSize : 17 ≤ input.len
  inputWf : input.wf = true
  metadataPositive : 0 < metadataLength
  metadataStartBound : 8 ≤ metadataStart
  metadataBounds : metadataStart + metadataLength + 8 = input.len
  metadataDisjoint : metadataStart + metadataLength ≤ input.len - 8
  metadataWf : metadataBytes.wf = true
  metadataExact : metadataBytes.toList =
    (input.toList.drop metadataStart).take metadataLength
  metadataLengthWord : input.read (input.len - 8) 4 = metadataLength
  header : input.read 0 4 = magic
  footer : input.read (input.len - 4) 4 = magic

public def framing (input : KBytes) : Prop := Nonempty (LegacyFraming input)

def check (condition : Bool) : Except Error Unit :=
  if condition then .ok () else .error .malformed

def require {α : Type} (result : Option α) : Except Error α :=
  match result with
  | some value => .ok value
  | none => .error .malformed

def uint (bytes : KBytes) (offset width : Nat) : Except Error Nat :=
  require (bytes.readLE offset width)

def target (bytes : KBytes) (offset : Nat) : Except Error Nat := do
  let delta ← uint bytes offset 4
  check (4 ≤ delta && delta < 2^31)
  check (offset + delta < bytes.len)
  return offset + delta

structure FBTable where
  start : Nat
  stop : Nat
  vtable : Nat
  slots : Nat

def readFBTable (bytes : KBytes) (start : Nat) : Except Error FBTable := do
  check (4 ≤ start && start % 4 == 0)
  let delta ← uint bytes start 4
  check (delta ≠ 0)
  let vtable ← if delta < 2^31 then
    check (delta ≤ start)
    pure (start - delta)
  else
    pure (start + (2^32 - delta))
  check (4 ≤ vtable && vtable % 2 == 0)
  let vsize ← uint bytes vtable 2
  let osize ← uint bytes (vtable + 2) 2
  check (4 ≤ vsize && vsize % 2 == 0 && vtable + vsize ≤ bytes.len)
  check (4 ≤ osize && start + osize ≤ bytes.len)
  check (vtable + vsize ≤ start || start + osize ≤ vtable)
  return ⟨start, start + osize, vtable, (vsize - 4) / 2⟩

def slot (bytes : KBytes) (table : FBTable) (index width : Nat) :
    Except Error (Option Nat) := do
  if table.slots ≤ index then return none
  let delta ← uint bytes (table.vtable + 4 + index * 2) 2
  if delta == 0 then return none
  let position := table.start + delta
  check (4 ≤ delta && position % width = 0 && position + width ≤ table.stop)
  return some position

def scalar (bytes : KBytes) (table : FBTable) (index width : Nat) :
    Except Error Nat := do
  match ← slot bytes table index width with
  | none => return 0
  | some position => uint bytes position width

def signedNat (bytes : KBytes) (offset width : Nat) : Except Error Nat := do
  let value ← uint bytes offset width
  check (value < 2^(8 * width - 1))
  return value

def signedScalar (bytes : KBytes) (table : FBTable) (index width : Nat) :
    Except Error Nat := do
  match ← slot bytes table index width with
  | none => pure 0
  | some position => signedNat bytes position width

def absent (bytes : KBytes) (table : FBTable) (index : Nat) : Except Error Unit := do
  match ← slot bytes table index 4 with
  | none => pure ()
  | some _ => throw (.unsupportedUnion index)

def tableShape (table : FBTable) (maxSlots : Nat) : Except Error Unit :=
  if table.slots ≤ maxSlots then .ok () else .error (.unsupportedFields table.slots)

def reference (bytes : KBytes) (table : FBTable) (index : Nat) :
    Except Error (Option Nat) := do
  match ← slot bytes table index 4 with
  | none => return none
  | some position => return some (← target bytes position)

def stringAt (bytes : KBytes) (position : Nat) : Except Error String := do
  let count ← uint bytes position 4
  let first := position + 4
  check (position % 4 = 0 && first + count < bytes.len)
  check ((← uint bytes (first + count) 1) = 0)
  let some value := String.fromUTF8? (bytes.slice first count).toByteArray
    | throw .malformed
  return value

def optionalString (bytes : KBytes) (table : FBTable) (index : Nat) :
    Except Error String :=
  do
    match ← reference bytes table index with
    | none => return ""
    | some position => return (← stringAt bytes position)

def vector (bytes : KBytes) (table : FBTable) (index stride : Nat) :
    Except Error (Nat × Nat) := do
  let some position ← reference bytes table index | return (0, 0)
  let count ← uint bytes position 4
  let first := position + 4
  check (position % 4 = 0 && first + count * stride ≤ bytes.len)
  return (first, count)

def decodeType : Nat → Except Error ValueType
  | 0 => pure .bool
  | 1 => pure .int8
  | 2 => pure .int16
  | 3 => pure .int32
  | 4 => pure .int64
  | 5 => pure .uint8
  | 6 => pure .uint16
  | 7 => pure .uint32
  | 8 => pure .uint64
  | 9 => pure .float32
  | 10 => pure .float64
  | 11 => pure .utf8
  | 12 => pure .binary
  | 17 => pure .largeUtf8
  | 18 => pure .largeBinary
  | value => throw (.unsupportedType value)

def decodeEncoding : Nat → Except Error Encoding
  | 0 => pure .plain
  | 1 => pure .dictionary
  | value => throw (.unsupportedEncoding value)

def readPrimitiveArray (bytes : KBytes) (position : Nat) :
    Except Error PrimitiveArray := do
  let table ← readFBTable bytes position
  tableShape table 6
  let typeCode ← scalar bytes table 0 1
  let encodingCode ← scalar bytes table 1 1
  let type ← decodeType typeCode
  let encoding ← decodeEncoding encodingCode
  return {
    type := type
    encoding := encoding
    offset := ← signedScalar bytes table 2 8
    length := ← signedScalar bytes table 3 8
    nullCount := ← signedScalar bytes table 4 8
    totalBytes := ← signedScalar bytes table 5 8 }

def readColumn (bytes : KBytes) (position : Nat) : Except Error Column := do
  let table ← readFBTable bytes position
  tableShape table 5
  absent bytes table 2
  absent bytes table 3
  let some valuesPosition ← reference bytes table 1 | throw .malformed
  return {
    name := ← optionalString bytes table 0
    values := ← readPrimitiveArray bytes valuesPosition
    userMetadata := ← optionalString bytes table 4 }

def readColumns (bytes : KBytes) (first : Nat) : Nat → Nat → Except Error (List Column)
  | _, 0 => pure []
  | index, remaining + 1 => do
      let column ← readColumn bytes (← target bytes (first + index * 4))
      return column :: (← readColumns bytes first (index + 1) remaining)

public def readTableMetadata {input : KBytes} (framing : LegacyFraming input) : Except Error Table := do
  let bytes := framing.metadataBytes
  let root ← target bytes 0
  let table ← readFBTable bytes root
  tableShape table 5
  let version ← signedScalar bytes table 3 4
  if version ≠ metadataVersion then throw (.unsupportedVersion version)
  let (first, count) ← vector bytes table 2 4
  return {
    description := ← optionalString bytes table 0
    numRows := ← signedScalar bytes table 1 8
    columns := ← readColumns bytes first 0 count
    version := version
    metadata := ← optionalString bytes table 4 }

public structure LegacyEvidence where
  idlRevision : String
  referenceRevision : String
  fixtureSha256 : String
  deriving DecidableEq, Repr

/- A V1 candidate carries provenance while the metadata parser and table
   relation are assembled. -/
public structure Candidate where
  input : KBytes
  table : AbstractTable
  evidence : LegacyEvidence

end Silmaril.Formats.Feather.V1
