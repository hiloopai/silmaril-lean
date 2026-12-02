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

def valueTableExtra : Arrow.FieldType → Nat
  | .utf8 => 0
  | .int32 => 16

def fieldSizeFor (field : Field) (kind : Arrow.FieldType) : Nat :=
  let size := 105 + valueTableExtra kind + field.name.utf8ByteSize
  size + Arrow.Writer.padding size

def fieldSize (field : Field) : Nat := fieldSizeFor field .utf8

/-- The value table lies between the field and DictionaryEncoding tables.
The Int32 fragment adds 16 bytes, preserving the aligned dictionary ID. -/
def typedFieldFragment (field : Field) (kind : Arrow.FieldType) (indexBits : Nat) (signed : Bool) : KBytes :=
  let nullable := if field.nullable then 1 else 0
  let ordered := if field.ordered then 1 else 0
  let name := Arrow.Writer.emitWords 1 (field.name.toByteArray.data.toList.map UInt8.toNat)
  let extra := valueTableExtra kind
  let (tag, typeOffset, typeTable) := match kind with
    | .utf8 => (5, 12, words [halfwords 4 4, 4])
    | .int32 => (2, 16, words [halfwords 8 12, halfwords 4 8, 8, 32, 1, 0])
  let fragment :=
    words [halfwords 14 20, halfwords 4 8, halfwords 9 12, halfwords 16 0,
      16, 80 + extra, nullable + tag * 256, typeOffset, 24 + extra] ++
    (typeTable ++ (words [halfwords 12 24, halfwords 8 16, halfwords 20 0, 12, 0] ++
      (longs [idWord field.id] ++
        (words [16, ordered, halfwords 8 12, halfwords 4 8, 8, indexBits, if signed then 1 else 0, name.len] ++
          (name ++ KBytes.zeros 1)))))
  pad fragment

def fieldFragmentFor (field : Field) (indexBits : Nat) (signed : Bool) : KBytes :=
  typedFieldFragment field .utf8 indexBits signed

def fieldFragmentWith (field : Field) (indexBits : Nat) : KBytes :=
  fieldFragmentFor field indexBits true

def fieldFragment (field : Field) : KBytes := fieldFragmentWith field 32

def schemaPayload (field : Field) : KBytes :=
  words [halfwords 8 8, halfwords 0 4, 8, 4, 1, 20] ++ fieldFragment field

def schemaSize (field : Field) : Nat := 48 + 24 + fieldSize field

def dictionarySizeFor (kind : Arrow.FieldType) : Nat := batchSize 1 kind.bufferCount + 40

def dictionarySize : Nat := dictionarySizeFor .utf8

def recordSize : Nat := batchSize 1 2

def footerSize (field : Field) (dictionaries records : Nat) : Nat :=
  48 + 24 * (dictionaries + records) + 24 + fieldSize field

/-- The DictionaryBatch table starts at 64. A base omits isDelta, and a
delta stores true at byte 68. The nested batch uses the record encoding. -/
def dictionaryMetadataWith (id : Int) (delta : Bool) (payload : KBytes) (bodyLength : Nat) : KBytes :=
  messagePrefix 2 64 bodyLength ++
    (words [halfwords 10 24, halfwords 8 16, if delta then 4 else 0, 0, 16, if delta then 1 else 0] ++
      (longs [idWord id] ++ (words [24, 0] ++ payload)))

def dictionaryMetadata (id : Int) (delta : Bool) (batch : RecordBatch) (bodyLength : Nat) : KBytes :=
  dictionaryMetadataWith id delta (batchPayload batch) bodyLength

/-- The dictionary Block array starts at byte 40. The record vector follows
it, and the Schema follows the record array. Both vectors retain input order. -/
def footerMetadataUsing (schemaTable : Nat) (schema : KBytes) (dictionaries records : List FileBlock) : KBytes :=
  let dictionaryBytes := 24 * dictionaries.length
  let schemaRef := 24 + schemaTable + dictionaryBytes + 24 * records.length
  let blocks := fun descriptors : List FileBlock =>
    longs (descriptors.flatMap fun block => [block.offset, block.metadataLength, block.bodyLength])
  words [16, halfwords 12 20, halfwords 4 8, halfwords 12 16, 12, 4,
    schemaRef, 8, 12 + dictionaryBytes, dictionaries.length] ++
    (blocks dictionaries ++ (words [0, records.length] ++ (blocks records ++ schema)))

def footerMetadataWith (schema : KBytes) (dictionaries records : List FileBlock) : KBytes :=
  footerMetadataUsing 8 schema dictionaries records

def footerMetadata (field : Field) (dictionaries records : List FileBlock) : KBytes :=
  footerMetadataWith (schemaPayload field) dictionaries records

def typedDictionaryInput (values : Arrow.Writer.ColumnValues) : Arrow.Writer.BatchInput :=
  ⟨values.length, [⟨"", true, values⟩]⟩

def dictionaryInput (dictionary : Stream.DictionaryValues) : Arrow.Writer.BatchInput :=
  typedDictionaryInput (.utf8 dictionary)

def recordInput (field : Field) (indices : Stream.Indices) : Arrow.Writer.BatchInput :=
  ⟨indices.length, [⟨field.name, field.nullable, .int32 indices⟩]⟩

def physicalLimits (limits : File.Limits) : ObservationLimits :=
  let rows := max limits.entries limits.totalRows
  ⟨limits.ipc, rows, rows⟩

def checkBody (limits : File.Limits) (batch : Arrow.Writer.BatchInput) : Except Error Unit :=
  (Arrow.Writer.checkInput (physicalLimits limits) batch).mapError .wire

def checkMetadataSize (limits : Arrow.Limits) (size : Nat) : Except Error Unit :=
  if size ≥ 2^31 then .error (.wire (.malformed .metadataLength))
  else if size > limits.metadataBytes then .error (.wire (.limit .metadataBytes))
  else .ok ()

def checkId (id : Int) : Except Error Unit :=
  if id < -(2^63 : Int) || id ≥ (2^63 : Int) then .error .dictionaryId else .ok ()

def checkMetadataAndRecordCounts (limits : File.Limits) (field : Field) (dictionaries : Nat)
    (batches : List Stream.Indices) : Except Error Unit := do
  let count := batches.length
  if count > limits.ipc.batches then throw (.wire (.limit .batches))
  if (batches.map List.length).sum > limits.totalRows then throw (.wire (.limit .totalRows))
  checkMetadataSize limits.ipc (schemaSize field)
  checkMetadataSize limits.ipc dictionarySize
  checkMetadataSize limits.ipc (footerSize field dictionaries count)
  if count ≠ 0 then checkMetadataSize limits.ipc recordSize

def checkRecordBodies (limits : File.Limits) (field : Field) (batches : List Stream.Indices) :
    Except Error Nat := do
  let records := batches.map (recordInput field)
  for record in records do
    checkBody limits record
  return (records.map (·.bodySize)).sum

def checkFileSize (limits : File.Limits) (field : Field)
    (dictionaries dictionaryBodies records recordBodies : Nat) : Except Error Unit := do
  let size := 8 + (8 + schemaSize field) + dictionaries * (8 + dictionarySize) + dictionaryBodies +
    records * (8 + recordSize) + recordBodies + 8 + footerSize field dictionaries records + 10
  if size ≥ 2^63 then throw (.wire (.malformed .batchLayout))
  if size > limits.wireBytes then throw .wireLimit

/-- Check representability, nullability and all size limits before serializing
metadata or allocating a body. The dictionary has its own entry budget. -/
def checkShapeAndLimits (limits : File.Limits) (input : Input) : Except Error Unit := do
  checkId input.field.id
  if input.dictionary.length > limits.entries then throw .entryLimit
  checkMetadataAndRecordCounts limits input.field 1 input.batches
  let base := dictionaryInput input.dictionary
  checkBody limits base
  let recordBodies ← checkRecordBodies limits input.field input.batches
  checkFileSize limits input.field 1 base.bodySize input.batches.length recordBodies

/-- Check signed indices in input order, sharing the array across batches
and retaining the ordinal and row of the first invalid index. -/
def expandBatches (dictionary : Array (Option String)) (ordinal : Nat) :
    List Stream.Indices → Except Error (List Stream.Batch)
  | [] => .ok []
  | indices :: rest => do
    let values ← (Stream.Internal.expandFrom dictionary indices 0).mapError (.indices ordinal)
    let batches ← expandBatches dictionary (ordinal + 1) rest
    return ⟨indices, values⟩ :: batches

structure AssemblyOf (Footer : Type) where
  bytes : KBytes
  footer : Footer
  schemaEnd : Nat
  footerStart : Nat
  footerLength : Nat

abbrev Assembly := AssemblyOf FileFooter

def frame (metadata body : KBytes) : KBytes :=
  StreamWriter.envelopeBytes metadata.len ++ (metadata ++ body)

def schemaFrame (field : Field) : KBytes :=
  frame (messagePrefix 1 56 0 ++ schemaPayload field) KBytes.empty

def typedDictionaryFrame (limits : File.Limits) (id : Int) (delta : Bool) (values : Arrow.Writer.ColumnValues) :
    Except Error FileWriter.RecordFrame := do
  let batch ← (Arrow.Writer.emitBatch (physicalLimits limits) (typedDictionaryInput values)).mapError .wire
  let metadata := dictionaryMetadata id delta batch.metadata batch.body.len
  return ⟨frame metadata batch.body, 8 + metadata.len, batch.body.len⟩

def dictionaryFrame (limits : File.Limits) (id : Int) (delta : Bool) (values : Stream.DictionaryValues) :
    Except Error FileWriter.RecordFrame :=
  typedDictionaryFrame limits id delta (.utf8 values)

def recordFrame (limits : File.Limits) (field : Field) (indices : Stream.Indices) :
    Except Error FileWriter.RecordFrame :=
  (FileWriter.emitRecord (physicalLimits limits) [Stream.Internal.indexField field]
    (recordInput field indices)).mapError .wire

def recordFrames (limits : File.Limits) (field : Field) (batches : List Stream.Indices) :
    Except Error (List FileWriter.RecordFrame) :=
  batches.mapM (recordFrame limits field)

def assembleStream (schema : KBytes) (base : FileWriter.RecordFrame)
    (frames : List FileWriter.RecordFrame) : KBytes :=
  let suffix := frames.foldr (fun frame tail => frame.bytes ++ tail) StreamWriter.eos
  (schema ++ (base.bytes ++ suffix)).canon 4096

/-- Pack a base, its deltas, and the records in wire order. The footer stores
the dictionary and record descriptors in their respective vectors. -/
def assembleFrames (field : Field) (base : FileWriter.RecordFrame)
    (deltas records : List FileWriter.RecordFrame) : AssemblyOf DeltaFileFooter :=
  let schema := schemaFrame field
  let schemaEnd := 8 + schema.len
  let baseBlock := base.block schemaEnd
  let (blocks, body) := FileWriter.packRecords baseBlock.endOffset (deltas ++ records)
  let deltaBlocks := blocks.take deltas.length
  let recordBlocks := blocks.drop deltas.length
  let footerStart := baseBlock.endOffset + body.len
  let footer := footerMetadata field (baseBlock :: deltaBlocks) recordBlocks
  let trailer := KBytes.leaf 4 footer.len ++ KBytes.leaf 6 FileReader.magic
  let bytes := KBytes.leaf 8 FileReader.magic ++
    (schema ++ (base.bytes ++ (body ++ (footer ++ trailer))))
  ⟨bytes.canon 4096, ⟨field, baseBlock, deltaBlocks, recordBlocks⟩, schemaEnd, footerStart, footer.len⟩

def assemble (limits : File.Limits) (input : Input) : Except Error Assembly := do
  let base ← dictionaryFrame limits input.field.id false input.dictionary
  let records ← recordFrames limits input.field input.batches
  let plan := assembleFrames input.field base [] records
  return ⟨plan.bytes, ⟨plan.footer.field, plan.footer.base, plan.footer.records⟩,
    plan.schemaEnd, plan.footerStart, plan.footerLength⟩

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
