module

public import Silmaril.Formats.Arrow.Framing.Defs
public import Init.Data.Vector.OfFn

/-! Checked FlatBuffers access for the Arrow V5 Message, Schema, Field and
RecordBatch IDLs. All offsets are relative to the padded metadata slice. -/

namespace Silmaril.Formats.Arrow

@[expose] public section

inductive FieldType where
  | int32 | utf8
  deriving DecidableEq, Repr

structure Field where
  name : String
  nullable : Bool
  type : FieldType
  deriving DecidableEq, Repr

namespace SchemaReader

/-- Byte order recorded in the Schema, independently of body decoder support. -/
inductive Endianness where
  | little | big
  deriving DecidableEq, Repr

def Endianness.code : Endianness → Nat
  | .little => 0
  | .big => 1

inductive DateUnit where
  | day | millisecond
  deriving DecidableEq, Repr

def DateUnit.code : DateUnit → Nat
  | .day => 0
  | .millisecond => 1

/-- An omitted Date unit has the IDL default MILLISECOND. -/
def DateUnit.normalize (encoded : Option Nat) : Except Error DateUnit :=
  match encoded.getD 1 with
  | 0 => .ok .day
  | 1 => .ok .millisecond
  | _ => .error (.malformed .flatbuffer)

inductive TimestampUnit where
  | second | millisecond | microsecond | nanosecond
  deriving DecidableEq, Repr

def TimestampUnit.code : TimestampUnit → Nat
  | .second => 0
  | .millisecond => 1
  | .microsecond => 2
  | .nanosecond => 3

/-- An omitted Timestamp unit has the IDL default SECOND. -/
def TimestampUnit.normalize (encoded : Option Nat) : Except Error TimestampUnit :=
  match encoded.getD 0 with
  | 0 => .ok .second
  | 1 => .ok .millisecond
  | 2 => .ok .microsecond
  | 3 => .ok .nanosecond
  | _ => .error (.malformed .flatbuffer)

/-- Reader-only type payloads. The existing writer and stream AST use
`Arrow.FieldType` independently. -/
inductive FieldType where
  | primitive (type : Arrow.FieldType)
  | date (unit : DateUnit)
  | timestamp (unit : TimestampUnit) (timezone : Option String)
  deriving DecidableEq, Repr

structure Field where
  name : String
  nullable : Bool
  type : FieldType
  deriving DecidableEq, Repr

structure Schema where
  endianness : Endianness
  fields : List Field
  deriving DecidableEq, Repr

end SchemaReader

namespace Binary

/-- Schema.fbs tag for Binary with signed 32-bit offsets. -/
def typeTag : Nat := 4

/-- A flat plain Binary field (Schema.fbs union tag 4). -/
structure Field where
  name : String
  nullable : Bool
  deriving DecidableEq, Repr

inductive SchemaError where
  | metadata (cause : Arrow.Error)
  | fieldCount (actual : Nat)
  deriving DecidableEq, Repr

end Binary

namespace LargeBinary

/-- A flat LargeBinary field (Schema.fbs union tag 19). -/
structure Field where
  name : String
  nullable : Bool
  deriving DecidableEq, Repr

end LargeBinary

namespace LargeUtf8

/-- A flat LargeUtf8 field (Schema.fbs union tag 20). -/
structure Field where
  name : String
  nullable : Bool
  deriving DecidableEq, Repr

end LargeUtf8

namespace ListInt32

/-- The admitted nested field is a nullable List with one nullable signed
Int32 child. Retain both names from the wire schema. -/
structure Field where
  name : String
  childName : String
  deriving DecidableEq, Repr

end ListInt32

namespace StructInt32

/-- Explicit second-child profile. The first child is always signed Int32. -/
inductive RightWidth where
  | int32
  | int64
  deriving DecidableEq, Repr

abbrev RightWidth.Value : RightWidth → Type
  | .int32 => Int32
  | .int64 => Int64

structure Child where
  name : String
  nullable : Bool
  deriving DecidableEq, Repr

/-- A nullable Struct with two signed Int32 children in declared order. -/
structure Field where
  name : String
  left : Child
  right : Child
  deriving DecidableEq, Repr

end StructInt32

structure FieldNode where
  length : Nat
  nullCount : Nat
  deriving DecidableEq, Repr

structure Buffer where
  offset : Nat
  length : Nat
  deriving DecidableEq, Repr

structure RecordBatch where
  rowCount : Nat
  nodes : List FieldNode
  buffers : List Buffer
  deriving DecidableEq, Repr

namespace BinaryView

inductive MetadataError where
  | metadata (cause : Arrow.Error)
  | nodeCount (actual : Nat)
  | countCardinality (actual : Nat)
  | negativeCount
  | dataBufferLimit
  | descriptorCount (expected actual : Nat)
  deriving DecidableEq, Repr

/-- Metadata for one preselected view field. The declared variadic count
determines the length and order of the data descriptor vector. -/
structure BatchMetadata (source : KBytes) (maxDataBuffers : Nat) where
  rowCount : Nat
  bodyLength : Nat
  node : FieldNode
  validity : Buffer
  views : Buffer
  countOffset : Nat
  dataCount : Nat
  data : Vector Buffer dataCount
  countWord : source.readLE countOffset 8 = some dataCount
  signedCount : dataCount < 2^63
  countWithin : dataCount ≤ maxDataBuffers

namespace Schema

inductive Kind where
  | binary | utf8
  deriving DecidableEq, Repr

def Kind.tag : Kind → Nat
  | .binary => 23
  | .utf8 => 24

def Kind.ofTag : Nat → Except Arrow.Error Kind
  | 23 => .ok .binary
  | 24 => .ok .utf8
  | tag => .error (.unsupported (.fieldType tag))

structure Field where
  name : String
  nullable : Bool
  kind : Kind
  deriving DecidableEq, Repr

inductive MetadataError where
  | metadata (cause : Arrow.Error)
  | fieldCount (actual : Nat)
  deriving DecidableEq, Repr

end Schema

end BinaryView

namespace MixedFlat

inductive Kind where
  | primitive (type : Arrow.FieldType)
  | view (type : BinaryView.Schema.Kind)
  deriving DecidableEq, Repr

def Kind.isView : Kind → Bool
  | .primitive _ => false
  | .view _ => true

def Kind.baseBuffers : Kind → Nat
  | .primitive .int32 | .view _ => 2
  | .primitive .utf8 => 3

structure Field where
  name : String
  nullable : Bool
  kind : Kind
  deriving DecidableEq, Repr

structure Metadata where
  batch : RecordBatch
  bodyLength : Nat
  counts : List Nat
  deriving DecidableEq, Repr

inductive MetadataError where
  | metadata (cause : Arrow.Error)
  | nodeCount (expected actual : Nat)
  | countCardinality (expected actual : Nat)
  | negativeCount (entry : Nat)
  | dataBufferLimit (entry : Nat)
  | totalDataBufferLimit
  | descriptorCount (expected actual : Nat)
  deriving DecidableEq, Repr


namespace LargeUtf8

/-- Opt-in schema kinds. LargeUtf8 shares the three-descriptor layout of
plain Utf8 and retains its distinct type for value decoding. -/
inductive Kind where
  | existing (kind : MixedFlat.Kind)
  | largeUtf8
  deriving DecidableEq, Repr

structure Field where
  name : String
  nullable : Bool
  kind : Kind
  deriving DecidableEq, Repr

/-- Project only the field's layout for the shared metadata and body binder. -/
def Field.layout (field : Field) : MixedFlat.Field :=
  ⟨field.name, field.nullable, match field.kind with
    | .existing kind => kind
    | .largeUtf8 => .primitive .utf8⟩

end LargeUtf8

end MixedFlat

inductive MessageHeader where
  | schema (fields : List Field)
  | recordBatch (batch : RecordBatch)
  deriving DecidableEq, Repr

structure Message where
  header : MessageHeader
  bodyLength : Nat
  deriving DecidableEq, Repr


/-- Arrow V5 File.fbs Block. Metadata length includes the continuation prefix
and padding. The offset is absolute from the leading magic. -/
structure FileBlock where
  offset : Nat
  metadataLength : Nat
  bodyLength : Nat
  deriving DecidableEq, Repr

def FileBlock.endOffset (block : FileBlock) : Nat :=
  block.offset + block.metadataLength + block.bodyLength

/-- Supported V5 footer fields in their original index order. Version,
dictionaries and custom metadata are checked before constructing this AST. -/
structure FileFooter where
  fields : List Field
  blocks : List FileBlock
  deriving DecidableEq, Repr

structure MixedFlat.FileFooter where
  fields : List MixedFlat.Field
  blocks : List FileBlock
  deriving DecidableEq, Repr

/-- Normalized footer Schema and ordered absolute block descriptors. -/
structure SchemaReader.FileFooter where
  schema : SchemaReader.Schema
  blocks : List FileBlock
  deriving DecidableEq, Repr

end

private def check (condition : Bool) : Except Error Unit :=
  if condition then .ok () else .error (.malformed .flatbuffer)

private def require {α : Type} (result : Option α) : Except Error α :=
  match result with
  | some value => .ok value
  | none => .error (.malformed .flatbuffer)

private def uint (bytes : KBytes) (atByte width : Nat) : Except Error Nat :=
  require (bytes.readLE atByte width)

private def natural64 (bytes : KBytes) (atByte : Nat) : Except Error Nat := do
  let value ← uint bytes atByte 8
  check (value < 2^63)
  return value

/-- Unsigned forward references are relative to the offset word itself. -/
private def target (bytes : KBytes) (atByte : Nat) : Except Error Nat := do
  let delta ← uint bytes atByte 4
  check (4 ≤ delta && delta < 2^31)
  return atByte + delta

private structure Table where
  start : Nat
  stop : Nat
  vtable : Nat
  slots : Nat

private def table (bytes : KBytes) (start : Nat) : Except Error Table := do
  check (4 ≤ start && start % 4 == 0)
  let delta ← uint bytes start 4
  -- Deduplicated vtables can appear on either side of a table.
  let vtable := if delta < 2^31 then start - delta else start + (2^32 - delta)
  check (4 ≤ vtable && vtable % 2 == 0)
  let vsize ← uint bytes vtable 2
  let osize ← uint bytes (vtable + 2) 2
  check (4 ≤ vsize && vsize % 2 == 0 && vtable + vsize ≤ bytes.len)
  check (4 ≤ osize && start + osize ≤ bytes.len)
  check (vtable + vsize ≤ start || start + osize ≤ vtable)
  return ⟨start, start + osize, vtable, (vsize - 4) / 2⟩

private def tableShape (value : Table) (maxSlots : Nat) : Except Error Unit :=
  if value.slots ≤ maxSlots then .ok () else .error (.unsupported .unknownMetadataSlots)

private def slot (bytes : KBytes) (value : Table) (index width : Nat) :
    Except Error (Option Nat) := do
  if value.slots ≤ index then return none
  let delta ← uint bytes (value.vtable + 4 + index * 2) 2
  if delta == 0 then return none
  let pos := value.start + delta
  check (4 ≤ delta && pos % width == 0 && pos + width ≤ value.stop)
  return some pos

private def scalar (bytes : KBytes) (value : Table) (index width : Nat) : Except Error Nat := do
  match ← slot bytes value index width with
  | none => return 0
  | some pos => uint bytes pos width

private def reference (bytes : KBytes) (value : Table) (index : Nat) :
    Except Error (Option Nat) := do
  (← slot bytes value index 4).mapM (target bytes)

private def bool (bytes : KBytes) (value : Table) (index : Nat) : Except Error Bool := do
  let raw ← scalar bytes value index 1
  check (raw ≤ 1)
  return raw == 1

/-- Vector readers check the whole fixed-stride extent before enumerating any
elements. A nonempty element area can have stricter alignment than the
length word. -/
private def vector (bytes : KBytes) (value : Table) (index stride align : Nat) :
    Except Error (Nat × Nat) := do
  let some pos ← reference bytes value index | return (0, 0)
  let count ← uint bytes pos 4
  let first := pos + 4
  check (pos % 4 == 0 && (count == 0 || first % align == 0) &&
    first + count * stride ≤ bytes.len)
  return (first, count)

private def emptyVector (bytes : KBytes) (value : Table) (index stride align : Nat)
    (reason : Unsupported) : Except Error Unit := do
  let (_, count) ← vector bytes value index stride align
  if count ≠ 0 then throw (.unsupported reason)

private def noTable (bytes : KBytes) (value : Table) (index : Nat)
    (reason : Unsupported) : Except Error Unit := do
  if let some pos ← reference bytes value index then
    let _ ← table bytes pos
    throw (.unsupported reason)

private def stringSpan (bytes : KBytes) (pos : Nat) : Except Error (Nat × Nat) := do
  let count ← uint bytes pos 4
  let first := pos + 4
  check (pos % 4 == 0 && first + count < bytes.len)
  check ((← uint bytes (first + count) 1) == 0)
  return (first, count)

private def stringAt (bytes : KBytes) (pos : Nat) : Except Error String := do
  let (first, count) ← stringSpan bytes pos
  let some name := String.fromUTF8? (bytes.slice first count).toByteArray
    | throw (.malformed .invalidUtf8)
  return name

private def optionalString (bytes : KBytes) (value : Table) (index : Nat) :
    Except Error (Option String) := do
  (← reference bytes value index).mapM (stringAt bytes)

private def string (bytes : KBytes) (value : Table) (index : Nat) : Except Error String := do
  return (← optionalString bytes value index).getD ""

private def checkSignedInteger (bytes : KBytes) (payload : Table) (expected : Nat) : Except Error Unit := do
  tableShape payload 2
  let width ← scalar bytes payload 0 4
  let signed ← bool bytes payload 1
  check (width == 8 || width == 16 || width == 32 || width == 64)
  if width != expected || !signed then throw (.unsupported .fieldInteger)

private def primitiveFieldType (bytes : KBytes) (tag : Nat) (payload : Table) :
    Except Error FieldType := do
  match tag with
  | 2 => do
    checkSignedInteger bytes payload 32
    return .int32
  | 5 => do
    tableShape payload 0
    return .utf8
  | _ => throw (.unsupported (.fieldType tag))

private def fieldWith {α β : Type} (bytes : KBytes) (pos : Nat)
    (typeOf : Nat → Table → Except Error α) (make : String → Bool → α → β) :
    Except Error β := do
  let value ← table bytes pos
  tableShape value 7
  let name ← string bytes value 0
  let nullable ← bool bytes value 1
  let tag ← scalar bytes value 2 1
  check (tag != 0)
  let payload ← table bytes (← require (← reference bytes value 3))
  let type ← typeOf tag payload
  noTable bytes value 4 .dictionary
  emptyVector bytes value 5 4 4 .nested
  emptyVector bytes value 6 4 4 .customMetadata
  return make name nullable type

private def field (bytes : KBytes) (pos : Nat) : Except Error Field :=
  fieldWith bytes pos (primitiveFieldType bytes) Field.mk

private def schemaFields {α : Type} (limits : Limits) (bytes : KBytes) (value : Table)
    (endianOf : Nat → Except Error α) (checkFeatures : Unit → Except Error Unit) :
    Except Error (α × Nat × Nat) := do
  tableShape value 4
  let endian ← endianOf (← scalar bytes value 0 2)
  let (first, count) ← vector bytes value 1 4 4
  if count > limits.fields then throw (.limit .fields)
  emptyVector bytes value 2 4 4 .customMetadata
  checkFeatures ()
  return (endian, first, count)

private def schemaWith {α β : Type} (limits : Limits) (bytes : KBytes) (value : Table)
    (endianOf : Nat → Except Error α) (fieldAt : Nat → Except Error β)
    (checkFeatures : Unit → Except Error Unit := fun () => emptyVector bytes value 3 8 8 .schemaFeatures) :
    Except Error (α × List β) := do
  let (endian, first, count) ← schemaFields limits bytes value endianOf checkFeatures
  let fields ← (List.range count).mapM fun index => do
    fieldAt (← target bytes (first + 4 * index))
  return (endian, fields)

private def schema (limits : Limits) (bytes : KBytes) (value : Table) :
    Except Error (List Field) :=
  (schemaWith limits bytes value
    (fun endian => if endian = 0 then .ok () else .error (.unsupported (.endianness endian)))
    (field bytes)).map Prod.snd

private def readSchemaEndianness : Nat → Except Error SchemaReader.Endianness
  | 0 => .ok .little
  | 1 => .ok .big
  | value => .error (.unsupported (.endianness value))

private def readSchemaFieldType (bytes : KBytes) (tag : Nat) (payload : Table) :
    Except Error SchemaReader.FieldType := do
  if tag = 8 then
    tableShape payload 1
    let unit ← (← slot bytes payload 0 2).mapM (fun pos => uint bytes pos 2)
    return .date (← SchemaReader.DateUnit.normalize unit)
  else if tag = 10 then
    tableShape payload 2
    let unit ← (← slot bytes payload 0 2).mapM (fun pos => uint bytes pos 2)
    return .timestamp (← SchemaReader.TimestampUnit.normalize unit) (← optionalString bytes payload 1)
  else
    return .primitive (← primitiveFieldType bytes tag payload)

private structure BatchVectors where
  rowCount : Nat
  nodeFirst : Nat
  nodeCount : Nat
  bufferFirst : Nat
  bufferCount : Nat

private def batchVectors (limits : Limits) (bytes : KBytes) (value : Table) :
    Except Error BatchVectors := do
  tableShape value 5
  let rowCount ← scalar bytes value 0 8
  check (rowCount < 2^63)
  if rowCount > limits.rows then throw (.limit .rows)
  let (nodeFirst, nodeCount) ← vector bytes value 1 16 8
  let (bufferFirst, bufferCount) ← vector bytes value 2 16 8
  return ⟨rowCount, nodeFirst, nodeCount, bufferFirst, bufferCount⟩

private def readNodeAt (bytes : KBytes) (first index : Nat) : Except Error FieldNode := do
  let pos := first + 16 * index
  return ⟨← natural64 bytes pos, ← natural64 bytes (pos + 8)⟩

private def readBufferAt (bytes : KBytes) (first index : Nat) : Except Error Buffer := do
  let pos := first + 16 * index
  return ⟨← natural64 bytes pos, ← natural64 bytes (pos + 8)⟩

private def bodyCompression (bytes : KBytes) (value : Table) : Except Error (Option Table) := do
  let compression ← (← reference bytes value 3).mapM (table bytes)
  if let some table := compression then tableShape table 2
  return compression

private def checkBufferCodec (codec : Nat) (bytes : KBytes) (value : Table) : Except Error Unit := do
  let some compression ← bodyCompression bytes value | throw (.unsupported .compression)
  -- Values omitted by the serializer default to LZ4_FRAME and BUFFER.
  if (← scalar bytes compression 0 1) ≠ codec || (← scalar bytes compression 1 1) ≠ 0 then
    throw (.unsupported .compression)

private def batch (limits : Limits) (bytes : KBytes) (value : Table)
    (codec : Option Nat := none) :
    Except Error RecordBatch := do
  let vectors ← batchVectors limits bytes value
  if vectors.nodeCount > limits.fields || vectors.bufferCount > 3 * limits.fields then
    throw (.limit .fields)
  match codec with
  | none => noTable bytes value 3 .compression
  | some expected => checkBufferCodec expected bytes value
  emptyVector bytes value 4 8 8 .variadicBuffers
  let nodes ← (List.range vectors.nodeCount).mapM (readNodeAt bytes vectors.nodeFirst)
  let buffers ← (List.range vectors.bufferCount).mapM (readBufferAt bytes vectors.bufferFirst)
  return ⟨vectors.rowCount, nodes, buffers⟩

private def messageParts (limits : Limits) (bytes : KBytes) :
    Except Error (Nat × Table × Nat) := do
  if !bytes.wf then throw (.malformed .source)
  if bytes.len > limits.metadataBytes then throw (.limit .metadataBytes)
  let value ← table bytes (← target bytes 0)
  tableShape value 5
  let version ← scalar bytes value 0 2
  if version ≠ 4 then throw (.unsupported (.metadataVersion version))
  let tag ← scalar bytes value 1 1
  check (tag != 0)
  let payload ← table bytes (← require (← reference bytes value 2))
  let bodyLength ← scalar bytes value 3 8
  if bodyLength ≥ 2^63 then throw (.malformed .bodyLength)
  emptyVector bytes value 4 4 4 .customMetadata
  return (tag, payload, bodyLength)

private def compressionFeature (bytes : KBytes) (value : Table) : Except Arrow.Error Bool := do
  let (first, count) ← vector bytes value 3 8 8
  if count = 0 then return false
  if count ≠ 1 || (← uint bytes first 8) ≠ 2 then throw (.unsupported .schemaFeatures)
  return true

private def compressionFeatures (bytes : KBytes) (value : Table) : Except Arrow.Error Unit :=
  (compressionFeature bytes value).map fun _ => ()


namespace Dictionary

/-- One dictionary-encoded Utf8 field with signed Int32 indices. -/
public structure Field where
  name : String
  nullable : Bool
  id : Int
  ordered : Bool
  deriving DecidableEq, Repr

/-- The logical field types admitted by the mixed dictionary stream profile. -/
public inductive MixedField where
  | int32 (name : String) (nullable : Bool)
  | dictionary (field : Dictionary.Field)
  deriving DecidableEq, Repr

public def MixedField.dictionary? : MixedField → Option Dictionary.Field
  | .int32 .. => none
  | .dictionary field => some field

/-- Both routes use physical signed Int32 slots in record bodies. -/
@[expose] public def MixedField.physical : MixedField → Arrow.Field
  | .int32 name nullable => ⟨name, nullable, .int32⟩
  | .dictionary field => ⟨field.name, field.nullable, .int32⟩

public inductive BatchKind where
  | dictionary (id : Int) (delta : Bool)
  | record
  deriving DecidableEq, Repr

public structure BatchMessage where
  kind : BatchKind
  metadata : RecordBatch
  bodyLength : Nat
  deriving DecidableEq, Repr

/-- The narrow file profile has exactly one dictionary block. -/
public structure FileFooter where
  field : Field
  dictionary : FileBlock
  records : List FileBlock
  deriving DecidableEq, Repr

/-- One base descriptor followed by the delta descriptors in footer order. -/
public structure DeltaFileFooter where
  field : Field
  base : FileBlock
  deltas : List FileBlock
  records : List FileBlock
  deriving DecidableEq, Repr

/-- A flat dictionary schema and its independent footer block vectors. -/
public structure ManyFileFooter where
  fields : List Field
  dictionaries : List FileBlock
  records : List FileBlock
  deriving DecidableEq, Repr

private def signedId (bytes : KBytes) (value : Table) : Except Error Int := do
  let word ← scalar bytes value 0 8
  return if word < 2^63 then Int.ofNat word else (Int.ofNat word) - 2^64

private def dictionaryFieldOf {α β : Type} (bytes : KBytes) (pos : Nat)
    (valueType : Nat → KBytes → Table → Except Error β) (indexType : Table → Except Error α)
    (defaultIndex : α) : Except Error (Field × β × α) := do
  let value ← table bytes pos
  tableShape value 7
  let name ← string bytes value 0
  let nullable ← bool bytes value 1
  let tag ← scalar bytes value 2 1
  let kind ← valueType tag bytes value
  let some dictPos ← reference bytes value 4 | throw (.unsupported .dictionary)
  let dict ← table bytes dictPos
  tableShape dict 4
  let id ← signedId bytes dict
  let index ← match ← reference bytes dict 1 with
    | none => pure defaultIndex
    | some indexPos => indexType (← table bytes indexPos)
  let ordered ← bool bytes dict 2
  if (← scalar bytes dict 3 2) ≠ 0 then throw (.unsupported .dictionary)
  emptyVector bytes value 5 4 4 .nested
  emptyVector bytes value 6 4 4 .customMetadata
  return (⟨name, nullable, id, ordered⟩, kind, index)

private def dictionaryFieldWith {α : Type} (bytes : KBytes) (pos : Nat)
    (indexType : Table → Except Error α) (defaultIndex : α) : Except Error (Field × α) :=
  (dictionaryFieldOf bytes pos (fun tag bytes value => do
    if tag ≠ 5 then throw (.unsupported (.fieldType tag))
    tableShape (← table bytes (← require (← reference bytes value 3))) 0)
    indexType defaultIndex).map fun (field, _, index) => (field, index)

private def dictionaryField (bytes : KBytes) (pos : Nat) : Except Error Field :=
  (dictionaryFieldWith bytes pos (fun index => checkSignedInteger bytes index 32) ()).map Prod.fst

private def replacementFeature (replacement : Bool) (bytes : KBytes) (payload : Table) :
    Except Error Bool := do
  let (first, count) ← vector bytes payload 3 8 8
  if count = 0 then return false
  if !replacement || count ≠ 1 || (← uint bytes first 8) ≠ 1 then
    throw (.unsupported .schemaFeatures)
  return true

private def dictionaryFeatures (replacement : Bool) (bytes : KBytes) (payload : Table) :
    Except Error Unit :=
  (replacementFeature replacement bytes payload).map fun _ => ()

private def dictionarySchema (replacement : Bool) (limits : Limits) (bytes : KBytes)
    (payload : Table) : Except Error Field := do
  let (_, first, count) ← schemaFields limits bytes payload
    (fun endian => if endian = 0 then .ok () else .error (.unsupported (.endianness endian)))
    (fun () => dictionaryFeatures replacement bytes payload)
  if count ≠ 1 then throw (.unsupported .dictionary)
  dictionaryField bytes (← target bytes first)

/-- Read one bodyless V5 dictionary Schema. The replacement stream profile
also admits the DICTIONARY_REPLACEMENT feature declaration. -/
public def readSchemaFor (replacement : Bool) (limits : Limits) (bytes : KBytes) : Except Error Field := do
  let (tag, payload, bodyLength) ← messageParts limits bytes
  if tag ≠ 1 then throw (.unsupported (.messageKind tag))
  if bodyLength ≠ 0 then throw (.malformed .bodyLength)
  dictionarySchema replacement limits bytes payload

/-- Read a bodyless V5 Schema declaring exactly one dictionary-encoded field. -/
@[expose] public def readSchema (limits : Limits) (bytes : KBytes) : Except Error Field :=
  readSchemaFor false limits bytes

/-- A bodyless V5 Schema with two flat dictionary fields in field order.
The stream reader checks that the IDs are distinct before routing frames. -/
public def readTwoFieldSchema (limits : Limits) (bytes : KBytes) :
    Except Error (Field × Field) := do
  let (tag, payload, bodyLength) ← messageParts limits bytes
  if tag ≠ 1 then throw (.unsupported (.messageKind tag))
  if bodyLength ≠ 0 then throw (.malformed .bodyLength)
  let (_, first, count) ← schemaFields limits bytes payload
    (fun endian => if endian = 0 then .ok () else .error (.unsupported (.endianness endian)))
    (fun () => dictionaryFeatures false bytes payload)
  if count ≠ 2 then throw (.unsupported .dictionary)
  return (← dictionaryField bytes (← target bytes first),
    ← dictionaryField bytes (← target bytes (first + 4)))

private def dictionaryFields (replacement : Bool) (limits : Limits) (bytes : KBytes) (payload : Table) :
    Except Error (Bool × List Field) := do
  let (_, first, count) ← schemaFields limits bytes payload
    (fun endian => if endian = 0 then .ok () else .error (.unsupported (.endianness endian)))
    (fun () => .ok ())
  let advertised ← replacementFeature replacement bytes payload
  if count = 0 then throw (.unsupported .dictionary)
  let fields ← (List.range count).mapM fun index => do
    dictionaryField bytes (← target bytes (first + 4 * index))
  return (advertised, fields)

/-- Parse ordered dictionary fields and report whether the supported
replacement feature was advertised. -/
public def readDictionaryFieldsFor (replacement : Bool) (limits : Limits) (bytes : KBytes) :
    Except Error (Bool × List Field) := do
  let (tag, payload, bodyLength) ← messageParts limits bytes
  if tag ≠ 1 then throw (.unsupported (.messageKind tag))
  if bodyLength ≠ 0 then throw (.malformed .bodyLength)
  dictionaryFields replacement limits bytes payload

/-- A bodyless V5 Schema declaring a bounded, nonempty list of flat
dictionary-encoded fields. ID distinctness is checked by the stream profile. -/
public def readDictionaryFields (limits : Limits) (bytes : KBytes) :
    Except Error (List Field) :=
  (readDictionaryFieldsFor false limits bytes).map Prod.snd

/-- A flat primitive value field or a Utf8 dictionary with signed Int32 indices. -/
public inductive MixedFlatField where
  | plain (field : Arrow.Field)
  | dictionary (field : Dictionary.Field)
  deriving DecidableEq, Repr

public def MixedFlatField.dictionary? : MixedFlatField → Option Dictionary.Field
  | .plain _ => none
  | .dictionary field => some field

@[expose] public def MixedFlatField.physical : MixedFlatField → Arrow.Field
  | .plain field => field
  | .dictionary field => ⟨field.name, field.nullable, .int32⟩

private def mixedFieldWith {α β : Type} (bytes : KBytes) (pos : Nat)
    (plainType : Nat → Table → Except Error α) (plain : String → Bool → α → β)
    (dictionary : Nat → Except Error β) : Except Error β := do
  if (← reference bytes (← table bytes pos) 4).isSome then
    dictionary pos
  else
    fieldWith bytes pos plainType plain

private def mixedSchemaUsing {α β : Type} (limits : Limits) (bytes : KBytes)
    (payload : Table) (parseField : Nat → Except Error β) (dictionary? : β → Option Field)
    (requirePlain : Bool) (features : Except Error α) : Except Error (α × List β) := do
  let (_, first, count) ← schemaFields limits bytes payload
    (fun endian => if endian = 0 then .ok () else .error (.unsupported (.endianness endian)))
    (fun () => .ok ())
  let advertised ← features
  let fields ← (List.range count).mapM fun index => do parseField (← target bytes (first + 4 * index))
  let dictionaries := fields.filterMap dictionary?
  if dictionaries.isEmpty || (requirePlain && dictionaries.length == fields.length) then
    throw (.unsupported .dictionary)
  return (advertised, fields)

private def mixedSchemaFor {β : Type} (replacement : Bool) (limits : Limits) (bytes : KBytes)
    (payload : Table) (parseField : Nat → Except Error β) (dictionary? : β → Option Field)
    (requirePlain : Bool) (compressed : Bool := false) : Except Error (Bool × List β) :=
  mixedSchemaUsing limits bytes payload parseField dictionary? requirePlain
    (if compressed then compressionFeature bytes payload else replacementFeature replacement bytes payload)

private def mixedSchemaWith {β : Type} (limits : Limits) (bytes : KBytes) (payload : Table)
    (parseField : Nat → Except Error β) (dictionary? : β → Option Field)
    (requirePlain : Bool := true) : Except Error (List β) :=
  (mixedSchemaFor false limits bytes payload parseField dictionary? requirePlain).map Prod.snd

private def readMixedFieldsWith {β : Type} (limits : Limits) (bytes : KBytes)
    (parseField : Nat → Except Error β) (dictionary? : β → Option Field)
    (requirePlain : Bool := true) : Except Error (List β) := do
  let (tag, payload, bodyLength) ← messageParts limits bytes
  if tag ≠ 1 then throw (.unsupported (.messageKind tag))
  if bodyLength ≠ 0 then throw (.malformed .bodyLength)
  mixedSchemaWith limits bytes payload parseField dictionary? requirePlain

/-- Read a bodyless V5 Schema containing both flat dictionary Utf8 fields
and ordinary signed Int32 fields, in their original order. -/
public def readMixedFields (limits : Limits) (bytes : KBytes) : Except Error (List MixedField) :=
  readMixedFieldsWith limits bytes (fun pos =>
    mixedFieldWith bytes pos (fun tag payload =>
      if tag = 2 then checkSignedInteger bytes payload 32 else .error (.unsupported (.fieldType tag)))
      (fun name nullable _ => .int32 name nullable) (fun pos => (dictionaryField bytes pos).map .dictionary))
    MixedField.dictionary?

private def mixedFlatField (bytes : KBytes) (pos : Nat) : Except Error MixedFlatField :=
  mixedFieldWith bytes pos (primitiveFieldType bytes) (fun name nullable kind => .plain ⟨name, nullable, kind⟩)
    (fun pos => (dictionaryField bytes pos).map .dictionary)

/-- Read both flat primitive value fields and dictionary fields in schema order. -/
public def readMixedFlatFields (limits : Limits) (bytes : KBytes) : Except Error (List MixedFlatField) :=
  readMixedFieldsWith limits bytes (mixedFlatField bytes) MixedFlatField.dictionary?

public inductive IndexWidth where
  | i8 | i16 | i32 | i64
  deriving DecidableEq, Repr

@[expose] public def IndexWidth.bytes : IndexWidth → Nat
  | .i8 => 1
  | .i16 => 2
  | .i32 => 4
  | .i64 => 8

public inductive SignedMixedField where
  | plain (field : Arrow.Field)
  | dictionary (field : Dictionary.Field) (width : IndexWidth)
  deriving DecidableEq, Repr

public def SignedMixedField.dictionary? : SignedMixedField → Option Dictionary.Field
  | .plain _ => none
  | .dictionary field _ => some field

public structure DictionaryIndexType where
  width : IndexWidth
  signed : Bool
  deriving DecidableEq, Repr

public inductive IntegerMixedField where
  | plain (field : Arrow.Field)
  | dictionary (field : Dictionary.Field) (indexType : DictionaryIndexType)
  deriving DecidableEq, Repr

public def IntegerMixedField.dictionary? : IntegerMixedField → Option Dictionary.Field
  | .plain _ => none
  | .dictionary field _ => some field

private def dictionaryIndexType (bytes : KBytes) (payload : Table) : Except Error DictionaryIndexType := do
  tableShape payload 2
  let width ← scalar bytes payload 0 4
  let signed ← bool bytes payload 1
  let index ← match width with
    | 8 => pure .i8
    | 16 => pure .i16
    | 32 => pure .i32
    | 64 => pure .i64
    | _ => throw (.malformed .flatbuffer)
  return ⟨index, signed⟩

private def signedIndexWidth (bytes : KBytes) (payload : Table) : Except Error IndexWidth := do
  let index ← dictionaryIndexType bytes payload
  if !index.signed then throw (.unsupported .fieldInteger)
  return index.width

private def signedMixedField (bytes : KBytes) (pos : Nat) : Except Error SignedMixedField :=
  mixedFieldWith bytes pos (primitiveFieldType bytes) (fun name nullable kind => .plain ⟨name, nullable, kind⟩)
    (fun pos => (dictionaryFieldWith bytes pos (signedIndexWidth bytes) .i32).map
      fun (field, width) => .dictionary field width)

/-- Read a mixed little-endian V5 Schema with per-field signed dictionary
indices. An omitted Arrow index type defaults to signed Int32. -/
public def readSignedMixedFields (limits : Limits) (bytes : KBytes) :
    Except Error (List SignedMixedField) :=
  readMixedFieldsWith limits bytes (signedMixedField bytes) SignedMixedField.dictionary?

private def integerMixedField (bytes : KBytes) (pos : Nat) : Except Error IntegerMixedField :=
  mixedFieldWith bytes pos (primitiveFieldType bytes) (fun name nullable kind => .plain ⟨name, nullable, kind⟩)
    (fun pos => (dictionaryFieldWith bytes pos (dictionaryIndexType bytes) ⟨.i32, true⟩).map
      fun (field, index) => .dictionary field index)

/-- Read mixed flat fields with per-field signedness and width. An omitted
dictionary index type defaults to signed Int32. -/
public def readIntegerMixedFields (limits : Limits) (bytes : KBytes) :
    Except Error (List IntegerMixedField) :=
  readMixedFieldsWith limits bytes (integerMixedField bytes) IntegerMixedField.dictionary?

/-- A flat field with its dictionary value type independent of the index type. -/
public inductive MixedValueField where
  | plain (field : Arrow.Field)
  | dictionary (field : Dictionary.Field) (valueType : Arrow.FieldType) (indexType : DictionaryIndexType)
  deriving DecidableEq, Repr

public def MixedValueField.dictionary? : MixedValueField → Option Dictionary.Field
  | .plain _ => none
  | .dictionary field .. => some field

private def mixedValueField (bytes : KBytes) (pos : Nat) : Except Error MixedValueField :=
  mixedFieldWith bytes pos (primitiveFieldType bytes) (fun name nullable kind => .plain ⟨name, nullable, kind⟩)
    (fun pos => (dictionaryFieldOf bytes pos (fun tag bytes value => do
      primitiveFieldType bytes tag (← table bytes (← require (← reference bytes value 3))))
      (dictionaryIndexType bytes) ⟨.i32, true⟩).map fun (field, kind, index) => .dictionary field kind index)

private def readMixedValueFieldsWith (replacement compressed : Bool) (limits : Limits) (bytes : KBytes) :
    Except Error (Bool × List MixedValueField) := do
  let (tag, payload, bodyLength) ← messageParts limits bytes
  if tag ≠ 1 then throw (.unsupported (.messageKind tag))
  if bodyLength ≠ 0 then throw (.malformed .bodyLength)
  mixedSchemaFor replacement limits bytes payload (mixedValueField bytes)
    MixedValueField.dictionary? false compressed

/-- The opted-in typed replacement stream also admits the singleton
DICTIONARY_REPLACEMENT Schema feature. -/
public def readMixedValueFieldsFor (replacement : Bool) :=
  readMixedValueFieldsWith replacement false

private def mixedCompressedReplacementFeatures (bytes : KBytes) (payload : Table) :
    Except Error (Bool × Bool) := do
  let (first, count) ← vector bytes payload 3 8 8
  match count with
  | 0 => return (false, false)
  | 1 =>
    match ← uint bytes first 8 with
    | 1 => return (true, false)
    | 2 => return (false, true)
    | _ => throw (.unsupported .schemaFeatures)
  | 2 =>
    let a ← uint bytes first 8
    let b ← uint bytes (first + 8) 8
    if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then return (true, true)
    else throw (.unsupported .schemaFeatures)
  | _ => throw (.unsupported .schemaFeatures)

/-- Read the bodyless V5 schema for the flat Utf8/Int32 dictionary-value profile. -/
public def readMixedValueFields (limits : Limits) (bytes : KBytes) :
    Except Error (List MixedValueField) :=
  readMixedFieldsWith limits bytes (mixedValueField bytes) MixedValueField.dictionary? false

/-- The normalized compression feature and fields shared by LZ4 stream and file schemas. -/
public def readMixedValueLz4Schema := readMixedValueFieldsWith false true

public abbrev readMixedValueCompressedSchema := readMixedValueLz4Schema

/-- The compressed typed streams accept absent features or COMPRESSED_BODY. -/
public def readMixedValueCompressedFields (limits : Limits) (bytes : KBytes) :
    Except Error (List MixedValueField) :=
  (readMixedValueCompressedSchema limits bytes).map Prod.snd

public def readMixedValueLz4Fields := readMixedValueCompressedFields

public structure MixedFileFooter where
  fields : List MixedFlatField
  dictionaries : List FileBlock
  records : List FileBlock
  deriving DecidableEq, Repr

public structure SignedMixedFileFooter where
  fields : List SignedMixedField
  dictionaries : List FileBlock
  records : List FileBlock
  deriving DecidableEq, Repr

public structure IntegerMixedFileFooter where
  fields : List IntegerMixedField
  dictionaries : List FileBlock
  records : List FileBlock
  deriving DecidableEq, Repr

public structure MixedValueFileFooter where
  fields : List MixedValueField
  dictionaries : List FileBlock
  records : List FileBlock
  deriving DecidableEq, Repr

public structure Lz4MixedValueFileFooter where
  compressedBody : Bool
  fields : List MixedValueField
  dictionaries : List FileBlock
  records : List FileBlock
  deriving DecidableEq, Repr

private def readBatchMessageFor (codec : Option Nat) (limits : Limits) (bytes : KBytes) :
    Except Error BatchMessage := do
  let (tag, payload, bodyLength) ← messageParts limits bytes
  match tag with
  | 2 =>
    tableShape payload 3
    let id ← signedId bytes payload
    let delta ← bool bytes payload 2
    let data ← table bytes (← require (← reference bytes payload 1))
    return ⟨.dictionary id delta, ← batch limits bytes data codec, bodyLength⟩
  | 3 => return ⟨.record, ← batch limits bytes payload codec, bodyLength⟩
  | 1 => throw (.malformed .schemaOrder)
  | _ => throw (.unsupported (.messageKind tag))

/-- Decode the original RecordBatch table in either kind without compression. -/
public def readBatchMessage := readBatchMessageFor none

/-- Decode a RecordBatch or nested dictionary batch using BUFFER/LZ4_FRAME. -/
public def readLz4BatchMessage := readBatchMessageFor (some 0)

/-- Decode a RecordBatch or nested dictionary batch using BUFFER/ZSTD. -/
public def readZstdBatchMessage := readBatchMessageFor (some 1)

end Dictionary

namespace BodyCompression

public structure Metadata where
  batch : RecordBatch
  bodyLength : Nat
  deriving DecidableEq, Repr

public inductive MetadataError where
  | metadata (cause : Arrow.Error)
  | missingCompression
  | unsupportedCodec (code : Nat)
  | unsupportedMethod (code : Nat)
  | nodeCount (expected actual : Nat)
  | descriptorCount (expected actual : Nat)
  deriving DecidableEq, Repr

/-- Refuse oversized compressed-profile metadata before validating the byte tree. -/
private def compressedMessageParts (limits : Limits) (bytes : KBytes) :
    Except Arrow.Error (Nat × Table × Nat) := do
  if bytes.len > limits.metadataBytes then throw (.limit .metadataBytes)
  messageParts limits bytes

private def primitiveSchema (limits : Limits) (bytes : KBytes) : Except Arrow.Error Table := do
  let (tag, payload, bodyLength) ← compressedMessageParts limits bytes
  if tag ≠ 1 then throw (.unsupported (.messageKind tag))
  if bodyLength ≠ 0 then throw (.malformed .bodyLength)
  return payload

private def littleEndian (endian : Nat) : Except Arrow.Error Unit :=
  if endian = 0 then .ok () else .error (.unsupported (.endianness endian))

/-- Admit a bodyless primitive V5 Schema with optional `COMPRESSED_BODY` (2).
The ordinary Schema readers retain their empty feature-vector check. -/
public def readSchema (limits : Limits) (bytes : KBytes) : Except Arrow.Error (List Field) := do
  let payload ← primitiveSchema limits bytes
  let (_, fields) ← schemaWith limits bytes payload littleEndian
    (field bytes) (fun () => compressionFeatures bytes payload)
  return fields

/-- Count bytes of the field-name spans before allocating strings. Count a
shared span each time a field references it. The schema reader diagnoses invalid
entries. They cannot materialize a name without a successful span check. -/
private def schemaNameBytesAt (limits : Limits) (bytes : KBytes) (payload : Table)
    (features : Unit → Except Arrow.Error Unit) : Except Arrow.Error Nat := do
  let (_, first, count) ← schemaFields limits bytes payload littleEndian features
  let mut total := 0
  for index in [0:count] do
    let size : Except Arrow.Error Nat := do
      let value ← table bytes (← target bytes (first + 4 * index))
      let some name ← reference bytes value 0 | return 0
      return (← stringSpan bytes name).2
    if let .ok size := size then total := total + size
  return total

public def schemaNameBytes (limits : Limits) (bytes : KBytes) : Except Arrow.Error Nat := do
  let payload ← primitiveSchema limits bytes
  schemaNameBytesAt limits bytes payload (fun () => compressionFeatures bytes payload)

/-- Bounded typed schema for compressed replacement streams. The two
supported features are independent and each may occur once. -/
public def readMixedValueReplacementSchema (nameCap : Nat) (limits : Limits) (bytes : KBytes) :
    Except Arrow.Error ((Bool × Bool) × List Dictionary.MixedValueField) := do
  let payload ← primitiveSchema limits bytes
  let features ← Dictionary.mixedCompressedReplacementFeatures bytes payload
  let nameBytes ← schemaNameBytesAt limits bytes payload (fun () => .ok ())
  if nameCap < nameBytes then throw (.limit .metadataBytes)
  Dictionary.mixedSchemaUsing limits bytes payload (Dictionary.mixedValueField bytes)
    Dictionary.MixedValueField.dictionary? false (.ok features)

private def checkCompression (expectedCodec : Nat) (bytes : KBytes) (value : Table) : Except MetadataError Unit := do
  let some compression ← (bodyCompression bytes value).mapError .metadata | throw .missingCompression
  -- Message.fbs defaults an omitted codec to LZ4_FRAME and method to BUFFER.
  let codec ← (scalar bytes compression 0 1).mapError .metadata
  if codec ≠ expectedCodec then throw (.unsupportedCodec codec)
  let method ← (scalar bytes compression 1 1).mapError .metadata
  if method ≠ 0 then throw (.unsupportedMethod method)

private def readMetadataFor (codec : Nat) (limits : Limits) (fields : List Field) (bytes : KBytes) :
    Except MetadataError Metadata := do
  let (tag, payload, bodyLength) ← (compressedMessageParts limits bytes).mapError .metadata
  if tag ≠ 3 then throw (.metadata (.unsupported (.messageKind tag)))
  let vectors ← (batchVectors limits bytes payload).mapError .metadata
  if fields.length > limits.fields || vectors.nodeCount > limits.fields then
    throw (.metadata (.limit .fields))
  if vectors.nodeCount ≠ fields.length then throw (.nodeCount fields.length vectors.nodeCount)
  checkCompression codec bytes payload
  (emptyVector bytes payload 4 8 8 .variadicBuffers).mapError .metadata
  let expected := (fields.map fun field => match field.type with
    | .int32 => 2
    | .utf8 => 3).sum
  if vectors.bufferCount ≠ expected then throw (.descriptorCount expected vectors.bufferCount)
  let nodes ← ((List.range vectors.nodeCount).mapM (readNodeAt bytes vectors.nodeFirst)).mapError .metadata
  let buffers ← ((List.range vectors.bufferCount).mapM (readBufferAt bytes vectors.bufferFirst)).mapError .metadata
  return ⟨⟨vectors.rowCount, nodes, buffers⟩, bodyLength⟩

/-- Read the original nodes and descriptors of a flat V5 BUFFER/ZSTD record. -/
public def readMetadata (limits : Limits) (fields : List Field) (bytes : KBytes) :
    Except MetadataError Metadata :=
  readMetadataFor 1 limits fields bytes

/-- Read the original nodes and descriptors of a flat V5 BUFFER/LZ4_FRAME record. -/
public def readLz4Metadata (limits : Limits) (fields : List Field) (bytes : KBytes) :
    Except MetadataError Metadata :=
  readMetadataFor 0 limits fields bytes

/-- Read the original nodes and descriptors of a flat V5 BUFFER record whose
`BodyCompression.codec` is `codec`. Ids 0 and 1 give `readLz4Metadata` and
`readMetadata`. -/
public def readMetadataWith (codec : Nat) (limits : Limits) (fields : List Field)
    (bytes : KBytes) : Except MetadataError Metadata :=
  readMetadataFor codec limits fields bytes

/-- The body codec named by a RecordBatch message: `none` when its
`compression` slot (field 3) is absent, otherwise the `codec` id of that
table. Message.fbs defaults an omitted codec to LZ4_FRAME (0) and an omitted
method to BUFFER (0); other methods are rejected. The id is not checked
against any collection here. -/
public def readBodyCodec (limits : Limits) (bytes : KBytes) :
    Except MetadataError (Option Nat) := do
  let (tag, payload, _) ← (compressedMessageParts limits bytes).mapError .metadata
  if tag ≠ 3 then throw (.metadata (.unsupported (.messageKind tag)))
  let some compression ← (bodyCompression bytes payload).mapError .metadata | return none
  let codec ← (scalar bytes compression 0 1).mapError .metadata
  let method ← (scalar bytes compression 1 1).mapError .metadata
  if method ≠ 0 then throw (.unsupportedMethod method)
  return some codec

end BodyCompression

namespace RecursiveSchema.Wire

public inductive Kind where
  | int32 | int64 | struct | list
  deriving DecidableEq, Repr

public def Kind.tag : Kind → Nat
  | .int32 | .int64 => 2
  | .struct => 13
  | .list => 12

/-- The local Field table and the extent of its original child offset vector.
An absent vector has extent `(0, 0)`. -/
public structure FieldHeader (K : Type := Kind) where
  name : Option String
  nullable : Bool
  kind : K
  childrenFirst : Nat
  childrenCount : Nat
  deriving DecidableEq, Repr

/-- Find the root field vector of a bodyless little-endian V5 Schema. -/
public def rootFields (limits : Limits) (bytes : KBytes) : Except Error (Nat × Nat) := do
  let (tag, schema, bodyLength) ← messageParts limits bytes
  if tag ≠ 1 then throw (.unsupported (.messageKind tag))
  if bodyLength ≠ 0 then throw (.malformed .bodyLength)
  tableShape schema 4
  let endian ← scalar bytes schema 0 2
  if endian ≠ 0 then throw (.unsupported (.endianness endian))
  emptyVector bytes schema 2 4 4 .customMetadata
  emptyVector bytes schema 3 8 8 .schemaFeatures
  vector bytes schema 1 4 4

/-- Resolve one uoffset relative to its original word, aligned and bounded by
the caller's checked vector. The target table is checked by `fieldHeader`. -/
public def fieldOffset (bytes : KBytes) (word : Nat) : Except Error Nat :=
  target bytes word


/-- The checked type alternatives. The Binary alternative is gated independently
of Boolean and uses the same discriminator as the flat Binary schema reader. -/
public inductive KindTag {K : Type} (signed : Kind → K) (boolean binary : Option K) : Nat → K → Prop where
  | native (kind : Kind) : KindTag signed boolean binary kind.tag (signed kind)
  | boolean {kind} : boolean = some kind → KindTag signed boolean binary 6 kind
  | binary {kind} : binary = some kind → KindTag signed boolean binary Arrow.Binary.typeTag kind

private def readKind {K : Type} (signed : Kind → K) (boolean binary : Option K)
    (bytes : KBytes) (tag : Nat) (payload : Table) : Except Error {kind // KindTag signed boolean binary tag kind} := do
  if tagged : tag = Arrow.Binary.typeTag then
    match selected : binary with
    | none => throw (.unsupported (.fieldType tag))
    | some kind =>
      tableShape payload 0
      return ⟨kind, tagged.symm ▸ .binary selected⟩
  else
    match selectedTag : tag with
    | 2 => do
      let width ← scalar bytes payload 0 4
      checkSignedInteger bytes payload width
      match width with
      | 32 => return ⟨signed .int32, selectedTag.symm ▸ .native .int32⟩
      | 64 => return ⟨signed .int64, selectedTag.symm ▸ .native .int64⟩
      | _ => throw (.unsupported .fieldInteger)
    | 6 =>
      match selected : boolean with
      | none => throw (.unsupported (.fieldType 6))
      | some kind =>
        tableShape payload 0
        return ⟨kind, selectedTag.symm ▸ .boolean selected⟩
    | 12 => do
      tableShape payload 0
      return ⟨signed .list, selectedTag.symm ▸ .native .list⟩
    | 13 => do
      tableShape payload 0
      return ⟨signed .struct, selectedTag.symm ▸ .native .struct⟩
    | other => throw (.unsupported (.fieldType other))

private def fieldPrefix (bytes : KBytes) (position : Nat) : Except Error (Table × Option String × Bool × Nat) := do
  let value ← table bytes position
  tableShape value 7
  let name ← optionalString bytes value 0
  let nullable ← bool bytes value 1
  let tag ← scalar bytes value 2 1
  check (tag != 0)
  return (value, name, nullable, tag)

/-- Read the discriminator at its original Field table. -/
public def fieldTypeTag (bytes : KBytes) (position : Nat) : Except Error Nat :=
  (fieldPrefix bytes position).map (fun (_, _, _, tag) => tag)

public structure TaggedFieldHeader {K : Type} (signed : Kind → K) (boolean binary : Option K)
    (bytes : KBytes) (position : Nat) where
  header : FieldHeader K
  tag : Nat
  original : fieldTypeTag bytes position = .ok tag
  kind : KindTag signed boolean binary tag header.kind

/-- Check the original Field, its selected type table and checked child extent. -/
public def taggedFieldHeader {K : Type} (signed : Kind → K) (boolean binary : Option K)
    (bytes : KBytes) (position : Nat) : Except Error (TaggedFieldHeader signed boolean binary bytes position) := do
  match started : fieldPrefix bytes position with
  | .error cause => throw cause
  | .ok (value, name, nullable, tag) =>
    let payload ← table bytes (← require (← reference bytes value 3))
    let ⟨kind, chosen⟩ ← readKind signed boolean binary bytes tag payload
    noTable bytes value 4 .dictionary
    let (first, count) ← vector bytes value 5 4 4
    emptyVector bytes value 6 4 4 .customMetadata
    return ⟨⟨name, nullable, kind, first, count⟩, tag, by simp [fieldTypeTag, started, Except.map], chosen⟩

/-- Check one Field under the existing signed or Boolean/signed admission. -/
public def fieldHeaderFor {K : Type} (signed : Kind → K) (boolean : Option K)
    (bytes : KBytes) (position : Nat) : Except Error (FieldHeader K) :=
  (taggedFieldHeader signed boolean none bytes position).map TaggedFieldHeader.header

public def fieldHeader (bytes : KBytes) (position : Nat) : Except Error FieldHeader :=
  fieldHeaderFor id none bytes position

/-- Original fixed-stride vectors of an uncompressed V5 RecordBatch.
Offsets are relative to the padded Message metadata. -/
public structure BatchHeader where
  bodyLength : Nat
  rowCount : Nat
  nodeFirst : Nat
  nodeCount : Nat
  bufferFirst : Nat
  bufferCount : Nat
  deriving DecidableEq, Repr

/-- Check the shared V5 metadata and vector bounds before opening any
FieldNode or Buffer. The layout profile supplies the per-field buffer bound. -/
public def batchHeaderFor (buffersPerField : Nat) (limits : Limits) (bytes : KBytes) : Except Error BatchHeader := do
  let (tag, payload, bodyLength) ← messageParts limits bytes
  if tag ≠ 3 then throw (.unsupported (.messageKind tag))
  let vectors ← batchVectors limits bytes payload
  if vectors.nodeCount > limits.fields || vectors.bufferCount > buffersPerField * limits.fields then
    throw (.limit .fields)
  noTable bytes payload 3 .compression
  emptyVector bytes payload 4 8 8 .variadicBuffers
  return ⟨bodyLength, vectors.rowCount, vectors.nodeFirst, vectors.nodeCount,
    vectors.bufferFirst, vectors.bufferCount⟩

/-- Preserve the signed and Boolean/signed recursive descriptor bound. -/
public def batchHeader (limits : Limits) (bytes : KBytes) : Except Error BatchHeader :=
  batchHeaderFor 2 limits bytes

/-- Read the indexed original FieldNode in a checked RecordBatch vector. -/
public def batchNode (bytes : KBytes) (header : BatchHeader) (index : Nat) :
    Except Error FieldNode :=
  if index < header.nodeCount then readNodeAt bytes header.nodeFirst index
  else .error (.malformed .batchLayout)

/-- Read the indexed original Buffer in a checked RecordBatch vector. -/
public def batchBuffer (bytes : KBytes) (header : BatchHeader) (index : Nat) :
    Except Error Buffer :=
  if index < header.bufferCount then readBufferAt bytes header.bufferFirst index
  else .error (.malformed .batchLayout)

end RecursiveSchema.Wire

/-- Check the common V5 Message table and recover the body length for a
Schema or RecordBatch frame. The typed payload has its own decoder. -/
public def frameBodyLength (limits : Limits) (bytes : KBytes) : Except Error Nat := do
  let (tag, _, bodyLength) ← messageParts limits bytes
  if tag = 1 then
    if bodyLength = 0 then return 0
    else throw (.malformed .bodyLength)
  else if tag = 3 then return bodyLength
  else throw (.unsupported (.messageKind tag))

private def viewFieldKind (tag : Nat) (payload : Table) :
    Except Error BinaryView.Schema.Kind := do
  let kind ← BinaryView.Schema.Kind.ofTag tag
  tableShape payload 0
  return kind

private def singleBinarySchema {Field : Type} (limits : Limits) (bytes : KBytes)
    (typeTag : Nat) (makeField : String → Bool → Field) : Except Binary.SchemaError Field := do
  let (tag, payload, bodyLength) ← (messageParts limits bytes).mapError .metadata
  if tag ≠ 1 then throw (.metadata (.unsupported (.messageKind tag)))
  if bodyLength ≠ 0 then throw (.metadata (.malformed .bodyLength))
  let (_, fields) ← (schemaWith limits bytes payload
    (fun endian => if endian = 0 then .ok () else .error (.unsupported (.endianness endian)))
    (fun pos => fieldWith bytes pos
      (fun kind payload => do
        if kind ≠ typeTag then throw (.unsupported (.fieldType kind))
        tableShape payload 0)
      (fun name nullable () => makeField name nullable))).mapError .metadata
  let [field] := fields | throw (.fieldCount fields.length)
  return field

/-- Admit one plain Binary field from bodyless little-endian V5 Schema metadata. -/
public def Binary.readSchema (limits : Limits) (bytes : KBytes) :
    Except Binary.SchemaError Binary.Field :=
  singleBinarySchema limits bytes Binary.typeTag Binary.Field.mk

/-- Admit one LargeBinary field from bodyless little-endian V5 Schema metadata. -/
public def LargeBinary.readSchema (limits : Limits) (bytes : KBytes) :
    Except Binary.SchemaError LargeBinary.Field :=
  singleBinarySchema limits bytes 19 LargeBinary.Field.mk

/-- Admit one LargeUtf8 field from bodyless little-endian V5 Schema metadata. -/
public def LargeUtf8.readSchema (limits : Limits) (bytes : KBytes) :
    Except Binary.SchemaError LargeUtf8.Field :=
  singleBinarySchema limits bytes 20 LargeUtf8.Field.mk

/-- Read the bodyless little-endian V5 Schema of a standalone one-field
view batch. Its kind is independent of legacy and other Schema readers. -/
public def BinaryView.Schema.readMessage (limits : Limits) (bytes : KBytes) :
    Except BinaryView.Schema.MetadataError BinaryView.Schema.Field := do
  let (tag, payload, bodyLength) ← (messageParts limits bytes).mapError .metadata
  if tag ≠ 1 then throw (.metadata (.unsupported (.messageKind tag)))
  if bodyLength ≠ 0 then throw (.metadata (.malformed .bodyLength))
  let (_, fields) ← (schemaWith limits bytes payload
    (fun endian => if endian = 0 then .ok () else .error (.unsupported (.endianness endian)))
    (fun pos => fieldWith bytes pos viewFieldKind BinaryView.Schema.Field.mk)).mapError .metadata
  let [field] := fields | throw (.fieldCount fields.length)
  return field

/-- Read V5 RecordBatch metadata for one preselected BinaryView or Utf8View
field. Validate the singleton count vector and descriptor cardinality
before reading its individual descriptors. -/
public def BinaryView.readBatchMetadata (limits : Limits) (maxDataBuffers : Nat) (bytes : KBytes) :
    Except BinaryView.MetadataError (BinaryView.BatchMetadata bytes maxDataBuffers) := do
  let (tag, payload, bodyLength) ← (messageParts limits bytes).mapError .metadata
  if tag ≠ 3 then throw (.metadata (.unsupported (.messageKind tag)))
  let vectors ← (batchVectors limits bytes payload).mapError .metadata
  if vectors.nodeCount > limits.fields then throw (.metadata (.limit .fields))
  if vectors.nodeCount ≠ 1 then throw (.nodeCount vectors.nodeCount)
  (noTable bytes payload 3 .compression).mapError .metadata
  let (first, entries) ← (vector bytes payload 4 8 8).mapError .metadata
  if entries ≠ 1 then throw (.countCardinality entries)
  match word : bytes.readLE first 8 with
  | none => throw (.metadata (.malformed .flatbuffer))
  | some count =>
    if signed : count < 2^63 then
      if within : count ≤ maxDataBuffers then
        if vectors.bufferCount ≠ 2 + count then
          throw (.descriptorCount (2 + count) vectors.bufferCount)
        let node ← (readNodeAt bytes vectors.nodeFirst 0).mapError .metadata
        let validity ← (readBufferAt bytes vectors.bufferFirst 0).mapError .metadata
        let views ← (readBufferAt bytes vectors.bufferFirst 1).mapError .metadata
        let data ← Vector.ofFnM
          (fun index : Fin count => (readBufferAt bytes vectors.bufferFirst (2 + index.val)).mapError .metadata)
        return ⟨vectors.rowCount, bodyLength, node, validity, views, first, count, data,
          word, signed, within⟩
      else throw .dataBufferLimit
    else throw .negativeCount

/-- A single List (type tag 12) whose sole child uses the existing
checked primitive field decoder. The legacy flat ASTs remain independent. -/
private def listInt32Field (parentNullable : Bool) (bytes : KBytes) (pos : Nat) : Except Error ListInt32.Field := do
  let value ← table bytes pos
  tableShape value 7
  let name ← string bytes value 0
  let nullable ← bool bytes value 1
  let tag ← scalar bytes value 2 1
  if tag ≠ 12 then throw (.unsupported (.fieldType tag))
  if nullable != parentNullable then throw (.unsupported .nested)
  let payload ← table bytes (← require (← reference bytes value 3))
  tableShape payload 0
  noTable bytes value 4 .dictionary
  let (start, count) ← vector bytes value 5 4 4
  if count ≠ 1 then throw (.unsupported .nested)
  let child ← field bytes (← target bytes start)
  if !child.nullable || child.type != .int32 then throw (.unsupported .nested)
  emptyVector bytes value 6 4 4 .customMetadata
  return ⟨name, child.name⟩

/-- Admit a bodyless, little-endian V5 List<Int32> schema message. -/
public def ListInt32.readSchemaFor (parentNullable : Bool) (limits : Limits) (bytes : KBytes) : Except Error ListInt32.Field := do
  let (tag, payload, bodyLength) ← messageParts limits bytes
  if tag ≠ 1 then throw (.unsupported (.messageKind tag))
  if bodyLength ≠ 0 then throw (.malformed .bodyLength)
  let (_, fields) ← schemaWith { limits with fields := min 1 limits.fields } bytes payload
    (fun endian => if endian = 0 then .ok () else .error (.unsupported (.endianness endian)))
    (listInt32Field parentNullable bytes)
  let [selected] := fields | throw (.unsupported .nested)
  return selected

@[expose] public def ListInt32.readSchema := ListInt32.readSchemaFor true

private def structRightChild (width : StructInt32.RightWidth) (bytes : KBytes) (pos : Nat) :
    Except Error (StructInt32.Child × Bool) :=
  match width with
  | .int32 => (field bytes pos).map (fun child => (⟨child.name, child.nullable⟩, child.type == .int32))
  | .int64 =>
    fieldWith bytes pos
      (fun tag payload => do
        if tag ≠ 2 then throw (.unsupported (.fieldType tag))
        checkSignedInteger bytes payload 64)
      (fun name nullable () => (⟨name, nullable⟩, true))

private def structInt32Field (width : StructInt32.RightWidth) (bytes : KBytes) (pos : Nat) :
    Except Error StructInt32.Field := do
  let value ← table bytes pos
  tableShape value 7
  let name ← string bytes value 0
  let nullable ← bool bytes value 1
  let tag ← scalar bytes value 2 1
  if tag ≠ 13 then throw (.unsupported (.fieldType tag))
  if !nullable then throw (.unsupported .nested)
  let payload ← table bytes (← require (← reference bytes value 3))
  tableShape payload 0
  noTable bytes value 4 .dictionary
  let (start, count) ← vector bytes value 5 4 4
  if count ≠ 2 then throw (.unsupported .nested)
  let left ← field bytes (← target bytes start)
  let (right, rightType) ← structRightChild width bytes (← target bytes (start + 4))
  if left.type != .int32 || !rightType then throw (.unsupported .nested)
  emptyVector bytes value 6 4 4 .customMetadata
  return ⟨name, ⟨left.name, left.nullable⟩, right⟩

/-- Admit the explicitly selected signed second-child width, with a signed
Int32 first child, in one bodyless little-endian V5 Struct Schema. -/
public def StructInt32.readSchemaFor (width : StructInt32.RightWidth) (limits : Limits) (bytes : KBytes) :
    Except Error StructInt32.Field := do
  let (tag, payload, bodyLength) ← messageParts limits bytes
  if tag ≠ 1 then throw (.unsupported (.messageKind tag))
  if bodyLength ≠ 0 then throw (.malformed .bodyLength)
  if limits.fields < 3 then throw (.limit .fields)
  let (_, fields) ← schemaWith { limits with fields := 1 } bytes payload
    (fun endian => if endian = 0 then .ok () else .error (.unsupported (.endianness endian)))
    (structInt32Field width bytes)
  let [selected] := fields | throw (.unsupported .nested)
  return selected

/-- The original profile requires two signed Int32 children. -/
@[expose] public def StructInt32.readSchema := StructInt32.readSchemaFor .int32

private def mixedFieldKind (bytes : KBytes) (tag : Nat) (payload : Table) :
    Except Error MixedFlat.Kind := do
  if tag == 23 || tag == 24 then
    return .view (← viewFieldKind tag payload)
  return .primitive (← primitiveFieldType bytes tag payload)

private def mixedSchemaWith {α : Type} (limits : Limits) (bytes : KBytes) (payload : Table)
    (fieldAt : Nat → Except Error α) : Except Error (List α) := do
  let (_, fields) ← schemaWith limits bytes payload
    (fun endian => if endian = 0 then .ok () else .error (.unsupported (.endianness endian)))
    fieldAt
  return fields

private def mixedSchema (limits : Limits) (bytes : KBytes) (payload : Table) :
    Except Error (List MixedFlat.Field) :=
  mixedSchemaWith limits bytes payload
    (fun pos => fieldWith bytes pos (mixedFieldKind bytes) MixedFlat.Field.mk)

private def readMixedSchema {α : Type} (limits : Limits) (bytes : KBytes)
    (decode : Table → Except Error (List α)) : Except Error (List α) := do
  let (tag, payload, bodyLength) ← messageParts limits bytes
  if tag ≠ 1 then throw (.unsupported (.messageKind tag))
  if bodyLength ≠ 0 then throw (.malformed .bodyLength)
  decode payload

/-- Admit the ordered fields of the bodyless little-endian mixed-flat Schema. -/
public def MixedFlat.readSchema (limits : Limits) (bytes : KBytes) :
    Except Error (List MixedFlat.Field) :=
  readMixedSchema limits bytes (mixedSchema limits bytes)

private def mixedLargeUtf8Kind (bytes : KBytes) (tag : Nat) (payload : Table) :
    Except Error MixedFlat.LargeUtf8.Kind := do
  if tag = 20 then
    tableShape payload 0
    return .largeUtf8
  return .existing (← mixedFieldKind bytes tag payload)

/-- Read the opt-in mixed schema with native LargeUtf8 (tag 20) in any
position, using the same V5 flat, little-endian checks. -/
public def MixedFlat.LargeUtf8.readSchema (limits : Limits) (bytes : KBytes) :
    Except Error (List MixedFlat.LargeUtf8.Field) :=
  readMixedSchema limits bytes fun payload =>
    mixedSchemaWith limits bytes payload
      (fun pos => fieldWith bytes pos (mixedLargeUtf8Kind bytes) MixedFlat.LargeUtf8.Field.mk)

/-- Bound count words and check the computed descriptor cardinality before
enumerating the nodes and descriptors. Count positions are view ordinals. -/
public def MixedFlat.readMetadata (limits : Limits) (perView totalData : Nat)
    (fields : List MixedFlat.Field) (bytes : KBytes) : Except MixedFlat.MetadataError MixedFlat.Metadata := do
  let (tag, payload, bodyLength) ← (messageParts limits bytes).mapError .metadata
  if tag ≠ 3 then throw (.metadata (.unsupported (.messageKind tag)))
  let vectors ← (batchVectors limits bytes payload).mapError .metadata
  if fields.length > limits.fields || vectors.nodeCount > limits.fields then
    throw (.metadata (.limit .fields))
  if vectors.nodeCount ≠ fields.length then throw (.nodeCount fields.length vectors.nodeCount)
  (noTable bytes payload 3 .compression).mapError .metadata
  let (first, entries) ← (vector bytes payload 4 8 8).mapError .metadata
  let expected := fields.countP (·.kind.isView)
  if entries ≠ expected then throw (.countCardinality expected entries)
  let counts ← (List.range entries).mapM fun entry => do
    let count ← (uint bytes (first + 8 * entry) 8).mapError MixedFlat.MetadataError.metadata
    if count ≥ 2^63 then throw (.negativeCount entry)
    if count > perView then throw (.dataBufferLimit entry)
    return count
  let dataCount := counts.sum
  if dataCount > totalData then throw .totalDataBufferLimit
  let expected := (fields.map (·.kind.baseBuffers)).sum + dataCount
  if vectors.bufferCount ≠ expected then throw (.descriptorCount expected vectors.bufferCount)
  let nodes ← ((List.range vectors.nodeCount).mapM (readNodeAt bytes vectors.nodeFirst)).mapError .metadata
  let buffers ← ((List.range vectors.bufferCount).mapM (readBufferAt bytes vectors.bufferFirst)).mapError .metadata
  return ⟨⟨vectors.rowCount, nodes, buffers⟩, bodyLength, counts⟩

private def normalizedSchema (limits : Limits) (bytes : KBytes) (payload : Table) :
    Except Error SchemaReader.Schema := do
  let (endian, fields) ← schemaWith limits bytes payload readSchemaEndianness
    (fun pos => fieldWith bytes pos (readSchemaFieldType bytes) SchemaReader.Field.mk)
  return ⟨endian, fields⟩

/-- Read a standalone V5 Schema message. The normalized type payloads and
schema byte order are available to readers without changing the existing IPC AST. -/
public def SchemaReader.readMessage (limits : Limits) (bytes : KBytes) :
    Except Error SchemaReader.Schema := do
  let (tag, payload, bodyLength) ← messageParts limits bytes
  if tag ≠ 1 then throw (.unsupported (.messageKind tag))
  if bodyLength ≠ 0 then throw (.malformed .bodyLength)
  normalizedSchema limits bytes payload

/-- Decode only the metadata slice of a V5 Message. The stream reader checks
the envelope, message order and batch layout against the schema and body. -/
public def readMessage (limits : Limits) (bytes : KBytes) : Except Error Message := do
  let (tag, payload, bodyLength) ← messageParts limits bytes
  let header ← match tag with
    | 1 => MessageHeader.schema <$> schema limits bytes payload
    | 3 => MessageHeader.recordBatch <$> batch limits bytes payload
    | _ => throw (.unsupported (.messageKind tag))
  return ⟨header, bodyLength⟩

private def fileFooterTable (limits : Limits) (bytes : KBytes) : Except Error Table := do
  if !bytes.wf then throw (.malformed .source)
  if bytes.len > limits.metadataBytes then throw (.limit .metadataBytes)
  let value ← table bytes (← target bytes 0)
  tableShape value 5
  let version ← scalar bytes value 0 2
  if version ≠ 4 then throw (.unsupported (.metadataVersion version))
  return value

private def readFileBlock (bytes : KBytes) (pos : Nat) : Except Error FileBlock := do
  let offset ← natural64 bytes pos
  let metadataLength ← uint bytes (pos + 8) 4
  check (metadataLength < 2^31)
  let bodyLength ← natural64 bytes (pos + 16)
  return ⟨offset, metadataLength, bodyLength⟩

private def fileRecordBlocks (limits : Limits) (bytes : KBytes) (value : Table) :
    Except Error (List FileBlock) := do
  let (first, count) ← vector bytes value 3 24 8
  if count > limits.batches then throw (.limit .batches)
  (List.range count).mapM fun index => readFileBlock bytes (first + 24 * index)

private def fileFooterWith {α : Type} (limits : Limits) (bytes : KBytes)
    (readSchemaTable : Table → Except Error α) : Except Error (α × List FileBlock) := do
  let value ← fileFooterTable limits bytes
  emptyVector bytes value 2 24 8 .dictionary
  emptyVector bytes value 4 4 4 .customMetadata
  let schemaTable ← table bytes (← require (← reference bytes value 1))
  let observed ← readSchemaTable schemaTable
  return (observed, ← fileRecordBlocks limits bytes value)

/-- Decode both Block vectors from a V5 footer with one dictionary descriptor. -/
public def Dictionary.readFileFooter (limits : Limits) (bytes : KBytes) :
    Except Error Dictionary.FileFooter := do
  let value ← fileFooterTable limits bytes
  let (first, count) ← vector bytes value 2 24 8
  if count ≠ 1 then throw (.unsupported .dictionary)
  emptyVector bytes value 4 4 4 .customMetadata
  let schemaTable ← table bytes (← require (← reference bytes value 1))
  let field ← Dictionary.dictionarySchema false limits bytes schemaTable
  return ⟨field, ← readFileBlock bytes first, ← fileRecordBlocks limits bytes value⟩

private def dictionaryFileFooterWith {α : Type} (limits : Limits) (extra : Nat) (bytes : KBytes)
    (readSchema : Table → Except Error α) : Except Error (α × List FileBlock × List FileBlock) := do
  let value ← fileFooterTable limits bytes
  let (first, count) ← vector bytes value 2 24 8
  if count > limits.fields + extra then throw (.limit .fields)
  emptyVector bytes value 4 4 4 .customMetadata
  let schemaTable ← table bytes (← require (← reference bytes value 1))
  let fields ← readSchema schemaTable
  let dictionaries ← (List.range count).mapM fun i => readFileBlock bytes (first + 24 * i)
  return (fields, dictionaries, ← fileRecordBlocks limits bytes value)

/-- Decode bounded vectors of dictionary and record blocks in footer order.
The indexed reader checks that each schema ID has exactly one full base. -/
public def Dictionary.readManyFileFooterWith (limits : Limits) (extra : Nat) (bytes : KBytes) :
    Except Error Dictionary.ManyFileFooter := do
  let (fields, dictionaries, records) ← dictionaryFileFooterWith limits extra bytes
    (fun schemaTable => (Dictionary.dictionaryFields false limits bytes schemaTable).map Prod.snd)
  return ⟨fields, dictionaries, records⟩

public def Dictionary.readManyFileFooter (limits : Limits) (bytes : KBytes) :
    Except Error Dictionary.ManyFileFooter :=
  Dictionary.readManyFileFooterWith limits 0 bytes

/-- Decode the mixed primitive and dictionary schema and both footer vectors. -/
public def Dictionary.readMixedFileFooter (limits : Limits) (bytes : KBytes) :
    Except Error Dictionary.MixedFileFooter := do
  let (fields, dictionaries, records) ← dictionaryFileFooterWith limits 0 bytes
    (fun schemaTable => Dictionary.mixedSchemaWith limits bytes schemaTable
      (Dictionary.mixedFlatField bytes) Dictionary.MixedFlatField.dictionary?)
  return ⟨fields, dictionaries, records⟩

/-- Decode the mixed signed-width schema and both vectors in footer order. -/
public def Dictionary.readSignedMixedFileFooter (limits : Limits) (bytes : KBytes) :
    Except Error Dictionary.SignedMixedFileFooter := do
  let (fields, dictionaries, records) ← dictionaryFileFooterWith limits 0 bytes
    (fun schemaTable => Dictionary.mixedSchemaWith limits bytes schemaTable
      (Dictionary.signedMixedField bytes) Dictionary.SignedMixedField.dictionary?)
  return ⟨fields, dictionaries, records⟩

/-- Decode a mixed per-field signedness schema and both vectors in footer order. -/
public def Dictionary.readIntegerMixedFileFooter (limits : Limits) (bytes : KBytes) :
    Except Error Dictionary.IntegerMixedFileFooter := do
  let (fields, dictionaries, records) ← dictionaryFileFooterWith limits 0 bytes
    (fun schemaTable => Dictionary.mixedSchemaWith limits bytes schemaTable
      (Dictionary.integerMixedField bytes) Dictionary.IntegerMixedField.dictionary?)
  return ⟨fields, dictionaries, records⟩

/-- Decode the flat mixed-value schema and both original block vectors.
The extra allowance bounds additional dictionary descriptors before reading them. -/
public def Dictionary.readMixedValueFileFooterWith (limits : Limits) (extra : Nat) (bytes : KBytes) :
    Except Error Dictionary.MixedValueFileFooter := do
  let (fields, dictionaries, records) ← dictionaryFileFooterWith limits extra bytes
    (fun schemaTable => Dictionary.mixedSchemaWith limits bytes schemaTable
      (Dictionary.mixedValueField bytes) Dictionary.MixedValueField.dictionary? false)
  return ⟨fields, dictionaries, records⟩

public def Dictionary.readMixedValueFileFooter (limits : Limits) (bytes : KBytes) :
    Except Error Dictionary.MixedValueFileFooter :=
  Dictionary.readMixedValueFileFooterWith limits 0 bytes

private def readCompressedMixedValueFileFooter (limits : Limits) (nameCap : Option Nat) (extra : Nat)
    (bytes : KBytes) :
    Except Error Dictionary.Lz4MixedValueFileFooter := do
  let ((compressed, fields), dictionaries, records) ← dictionaryFileFooterWith limits extra bytes
    (fun schemaTable => do
      if let some cap := nameCap then
        let charge ← BodyCompression.schemaNameBytesAt limits bytes schemaTable
          (fun () => compressionFeatures bytes schemaTable)
        if cap < charge then throw (.limit .metadataBytes)
      Dictionary.mixedSchemaFor false limits bytes schemaTable
        (Dictionary.mixedValueField bytes) Dictionary.MixedValueField.dictionary? false true)
  return ⟨compressed, fields, dictionaries, records⟩

/-- Bound the LZ4 dictionary footer vector including append descriptors. -/
public def Dictionary.readLz4MixedValueFileFooterWith (limits : Limits) (extra : Nat)
    (bytes : KBytes) : Except Error Dictionary.Lz4MixedValueFileFooter :=
  readCompressedMixedValueFileFooter limits none extra bytes

/-- Read a typed LZ4 file footer with the same feature policy as its opening Schema. -/
public def Dictionary.readLz4MixedValueFileFooter (limits : Limits) (bytes : KBytes) :
    Except Error Dictionary.Lz4MixedValueFileFooter :=
  Dictionary.readLz4MixedValueFileFooterWith limits 0 bytes

/-- A normalized compressed footer with a bounded allowance for dictionary updates. -/
public def Dictionary.readZstdMixedValueFileFooterWith (nameCap : Nat) (limits : Limits) (extra : Nat)
    (bytes : KBytes) : Except Error Dictionary.Lz4MixedValueFileFooter :=
  readCompressedMixedValueFileFooter limits (some nameCap) extra bytes

/-- The same normalized compressed footer, with a name-byte cap checked
before materializing the ZSTD profile's typed fields. -/
public def Dictionary.readZstdMixedValueFileFooter (nameCap : Nat) (limits : Limits) (bytes : KBytes) :
    Except Error Dictionary.Lz4MixedValueFileFooter :=
  Dictionary.readZstdMixedValueFileFooterWith nameCap limits 0 bytes

/-- Read the dictionary vector in footer order, bounding the number of deltas
before reading their descriptors. -/
public def Dictionary.readDeltaFileFooter (limits : Limits) (maxDeltas : Nat) (bytes : KBytes) :
    Except Error Dictionary.DeltaFileFooter := do
  let value ← fileFooterTable limits bytes
  let (first, count) ← vector bytes value 2 24 8
  if count = 0 then throw (.unsupported .dictionary)
  if count - 1 > maxDeltas then throw (.limit .batches)
  emptyVector bytes value 4 4 4 .customMetadata
  let schemaTable ← table bytes (← require (← reference bytes value 1))
  let field ← Dictionary.dictionarySchema false limits bytes schemaTable
  let base ← readFileBlock bytes first
  let deltas ← (List.range (count - 1)).mapM fun i => readFileBlock bytes (first + 24 * (i + 1))
  return ⟨field, base, deltas, ← fileRecordBlocks limits bytes value⟩

/-- Decode a dictionary Schema footer with an empty dictionary block vector.
The caller checks whether the record vector requires a dictionary base. -/
public def Dictionary.readFileFooterWithoutBase (limits : Limits) (bytes : KBytes) :
    Except Error (Dictionary.Field × List FileBlock) :=
  fileFooterWith limits bytes (Dictionary.dictionarySchema false limits bytes)

/-- Decode an Arrow V5 File.fbs footer for the primitive profile. -/
public def readFileFooter (limits : Limits) (bytes : KBytes) : Except Error FileFooter := do
  let (fields, blocks) ← fileFooterWith limits bytes (schema limits bytes)
  return ⟨fields, blocks⟩

/-- Decode a footer for the four mixed-flat field kinds. -/
public def MixedFlat.readFileFooter (limits : Limits) (bytes : KBytes) : Except Error MixedFlat.FileFooter := do
  let (fields, blocks) ← fileFooterWith limits bytes (mixedSchema limits bytes)
  return ⟨fields, blocks⟩

/-- Decode the footer through the same normalized Schema parser as a Message. -/
public def SchemaReader.readFileFooter (limits : Limits) (bytes : KBytes) :
    Except Error SchemaReader.FileFooter := do
  let (schema, blocks) ← fileFooterWith limits bytes (normalizedSchema limits bytes)
  return ⟨schema, blocks⟩

end Silmaril.Formats.Arrow
