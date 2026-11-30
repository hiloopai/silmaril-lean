module

public import Silmaril.Formats.Arrow.Dictionary.File.Defs
public import Silmaril.Formats.Arrow.FileWriter.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Writer

/-- A single declared field, its supplied dictionary in index order, and the
nullable signed indices for each record in file order. -/
structure Input where
  field : Field
  dictionary : Stream.DictionaryValues
  batches : List Stream.Indices

inductive Error where
  | wire (cause : Arrow.Error)
  | dictionaryId
  | entryLimit
  | wireLimit
  | indices (ordinal : Nat) (cause : Stream.Error)
  | readback (cause : File.OpenError)
  | readbackMismatch
  deriving DecidableEq, Repr

namespace Internal

open MetadataWriter.Wire

def idWord (id : Int) : Nat := (id % (2^64 : Int)).toNat

def fieldSize (field : Field) : Nat :=
  let size := 105 + field.name.utf8ByteSize
  size + Arrow.Writer.padding size

/-- The field, Utf8, DictionaryEncoding and Int tables begin at offsets
16, 40, 56 and 88 in the field fragment. The name starts at 100. -/
def schemaPayload (field : Field) : KBytes :=
  let nullable := if field.nullable then 1 else 0
  let ordered := if field.ordered then 1 else 0
  let name := Arrow.Writer.emitWords 1 (field.name.toByteArray.data.toList.map UInt8.toNat)
  let fragment :=
    words [halfwords 14 20, halfwords 4 8, halfwords 9 12, halfwords 16 0,
      16, 80, nullable + 5 * 256, 12, 24, halfwords 4 4, 4,
      halfwords 12 24, halfwords 8 16, halfwords 20 0, 12, 0] ++
    (longs [idWord field.id] ++
      (words [16, ordered, halfwords 8 12, halfwords 4 8, 8, 32, 1, name.len] ++
        (name ++ KBytes.zeros 1)))
  words [halfwords 8 8, halfwords 0 4, 8, 4, 1, 20] ++ pad fragment

def schemaSize (field : Field) : Nat := 48 + 24 + fieldSize field

def baseSize : Nat := batchSize 1 3 + 40

def recordSize : Nat := batchSize 1 2

def footerSize (field : Field) (records : Nat) : Nat :=
  72 + 24 * records + 24 + fieldSize field

/-- The DictionaryBatch table starts at 64. Its omitted isDelta slot defaults
to false. The nested RecordBatch payload shares the regular record encoding. -/
def baseMetadata (id : Int) (batch : RecordBatch) (bodyLength : Nat) : KBytes :=
  messagePrefix 2 64 bodyLength ++
    (words [halfwords 10 24, halfwords 8 16, 0, 0, 16, 0] ++
      (longs [idWord id] ++ (words [24, 0] ++ batchPayload batch)))

/-- The dictionary vector contains one 24-byte Block at byte 40. The record
vector starts its Block array at byte 72, followed by the original Schema. -/
def footerMetadata (field : Field) (base : FileBlock) (records : List FileBlock) : KBytes :=
  let count := records.length
  words [16, halfwords 12 20, halfwords 4 8, halfwords 12 16, 12, 4, 56 + 24 * count, 8, 36, 1] ++
    (longs [base.offset, base.metadataLength, base.bodyLength] ++
      (words [0, count] ++
        (longs (records.flatMap fun block => [block.offset, block.metadataLength, block.bodyLength]) ++
          schemaPayload field)))

def dictionaryInput (dictionary : Stream.DictionaryValues) : Arrow.Writer.BatchInput :=
  ⟨dictionary.length, [⟨"", true, .utf8 dictionary⟩]⟩

def recordInput (field : Field) (indices : Stream.Indices) : Arrow.Writer.BatchInput :=
  ⟨indices.length, [⟨field.name, field.nullable, .int32 indices⟩]⟩

def physicalLimits (limits : File.Limits) : ObservationLimits :=
  let rows := max limits.entries limits.totalRows
  ⟨limits.ipc, rows, rows⟩

def checkMetadataSize (limits : Arrow.Limits) (size : Nat) : Except Error Unit :=
  if size ≥ 2^31 then .error (.wire (.malformed .metadataLength))
  else if size > limits.metadataBytes then .error (.wire (.limit .metadataBytes))
  else .ok ()

/-- Check representability, nullability and all size limits before serializing
metadata or allocating a body. The dictionary has its own entry budget. -/
def checkShapeAndLimits (limits : File.Limits) (input : Input) : Except Error Unit := do
  if input.field.id < -(2^63 : Int) || input.field.id ≥ (2^63 : Int) then throw .dictionaryId
  if input.dictionary.length > limits.entries then throw .entryLimit
  let count := input.batches.length
  if count > limits.ipc.batches then throw (.wire (.limit .batches))
  if (input.batches.map List.length).sum > limits.totalRows then throw (.wire (.limit .totalRows))
  let schema := schemaSize input.field
  let footer := footerSize input.field count
  checkMetadataSize limits.ipc schema
  checkMetadataSize limits.ipc baseSize
  checkMetadataSize limits.ipc footer
  if count ≠ 0 then checkMetadataSize limits.ipc recordSize
  let base := dictionaryInput input.dictionary
  let records := input.batches.map (recordInput input.field)
  (Arrow.Writer.checkInput (physicalLimits limits) base).mapError .wire
  for record in records do
    (Arrow.Writer.checkInput (physicalLimits limits) record).mapError .wire
  let size := 8 + (8 + schema) + (8 + baseSize + base.bodySize) +
    count * (8 + recordSize) + (records.map (·.bodySize)).sum + 8 + footer + 10
  if size ≥ 2^63 then throw (.wire (.malformed .batchLayout))
  if size > limits.wireBytes then throw .wireLimit

/-- Check signed indices in input order, sharing the array across batches
and retaining the ordinal and row of the first invalid index. -/
def expandBatches (dictionary : Array (Option String)) (ordinal : Nat) :
    List Stream.Indices → Except Error (List Stream.Batch)
  | [] => .ok []
  | indices :: rest => do
    let values ← (Stream.Internal.expandFrom dictionary indices 0).mapError (.indices ordinal)
    let batches ← expandBatches dictionary (ordinal + 1) rest
    return ⟨indices, values⟩ :: batches

structure Assembly where
  bytes : KBytes
  footer : FileFooter
  schemaEnd : Nat
  footerStart : Nat
  footerLength : Nat

def frame (metadata body : KBytes) : KBytes :=
  StreamWriter.envelopeBytes metadata.len ++ (metadata ++ body)

def assemble (limits : File.Limits) (input : Input) : Except Error Assembly := do
  let schema := frame (messagePrefix 1 56 0 ++ schemaPayload input.field) KBytes.empty
  let base ← (Arrow.Writer.emitBatch (physicalLimits limits) (dictionaryInput input.dictionary)).mapError .wire
  let metadata := baseMetadata input.field.id base.metadata base.body.len
  let schemaEnd := 8 + schema.len
  let baseBlock : FileBlock := ⟨schemaEnd, 8 + metadata.len, base.body.len⟩
  let records ← (input.batches.mapM fun indices =>
    FileWriter.emitRecord (physicalLimits limits) [Stream.Internal.indexField input.field]
      (recordInput input.field indices)).mapError .wire
  let (blocks, body) := FileWriter.packRecords baseBlock.endOffset records
  let footerStart := baseBlock.endOffset + body.len
  let footer := footerMetadata input.field baseBlock blocks
  let trailer := KBytes.leaf 4 footer.len ++ KBytes.leaf 6 FileReader.magic
  let bytes := KBytes.leaf 8 FileReader.magic ++
    (schema ++ (frame metadata base.body ++ (body ++ (footer ++ trailer))))
  return ⟨bytes.canon 4096, ⟨input.field, baseBlock, blocks⟩, schemaEnd, footerStart, footer.len⟩

def Readback (limits : File.Limits) (input : Input) (wire : KBytes) : Prop :=
  ∃ (batches : List Stream.Batch) (index : File.Index limits wire),
    expandBatches input.dictionary.toArray 0 input.batches = .ok batches ∧
    File.readIndex limits wire = .ok index ∧ index.footer.field = input.field ∧
    index.dictionary.toList = input.dictionary ∧ index.observe = ⟨batches, none⟩

def emitChecked (limits : File.Limits) (input : Input) :
    Except Error {wire : KBytes // Readback limits input wire} := do
  checkShapeAndLimits limits input
  match expanded : expandBatches input.dictionary.toArray 0 input.batches with
  | .error cause => throw cause
  | .ok batches =>
    let plan ← assemble limits input
    match read : File.readIndex limits plan.bytes with
    | .error cause => throw (.readback cause)
    | .ok index =>
      if exact : (index.footer = plan.footer ∧ index.schemaEnd = plan.schemaEnd ∧
          index.span.start = plan.footerStart ∧ index.span.length = plan.footerLength) ∧
          index.footer.field = input.field ∧ index.dictionary.toList = input.dictionary ∧
            index.observe = ⟨batches, none⟩ then
        return ⟨plan.bytes, batches, index, expanded, read, exact.2⟩
      else
        throw .readbackMismatch

end Internal

/-- Write one full dictionary and the supplied record blocks. Return bytes
only after the strict file reader checks the index and recovers the supplied
dictionary and every ordered record. -/
def emit (limits : File.Limits) (input : Input) : Except Error KBytes :=
  (Internal.emitChecked limits input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.File.Writer
