module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Defs
public import Silmaril.Formats.Arrow.FileReader.Defs
import Init.Omega

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File

abbrev Limits := Stream.Limits

inductive BlockRole where
  | dictionary
  | record (ordinal : Nat)
  deriving DecidableEq, Repr

inductive OpenError where
  | wireLimit
  | sourceRepresentation
  | footer (cause : Arrow.Error)
  | schema (cause : Arrow.Error)
  | eos (offset : Nat) (cause : Arrow.Error)
  | descriptor (role : BlockRole) (offset : Nat) (cause : Arrow.Error)
  | block (role : BlockRole) (offset : Nat) (cause : Stream.Error)
  deriving DecidableEq, Repr

structure BatchError where
  offset : Nat
  cause : Stream.Error
  deriving DecidableEq, Repr

structure Observation where
  batches : List Stream.Batch
  failure : Option BatchError
  deriving DecidableEq, Repr

/-- A footer descriptor paired with its original modern envelope and typed
message. Body decoding uses only these checked extents. -/
abbrev BatchParser := Arrow.Limits → KBytes → Except Arrow.Error BatchMessage

structure CheckedBlock (limits : Limits) (input : KBytes) (descriptor : FileBlock)
    (parse : BatchParser := readBatchMessage) where
  message : BatchMessage
  envelope : readEnvelope limits.ipc input descriptor.offset =
    .ok (.metadata (descriptor.metadataLength - 8))
  metadata : parse limits.ipc
    (input.slice (descriptor.offset + 8) (descriptor.metadataLength - 8)) = .ok message
  bodyLength : message.bodyLength = descriptor.bodyLength

structure RecordBlock (limits : Limits) (input : KBytes) (parse : BatchParser := readBatchMessage) where
  descriptor : FileBlock
  block : CheckedBlock limits input descriptor parse
  kind : block.message.kind = .record

/-- The checked record vector and the dictionary shared by all its records. -/
structure RecordIndex (limits : Limits) (input : KBytes) (field : Field)
    (descriptors : List FileBlock) where
  source : input.wf = true
  dictionary : Array (Option String)
  records : List (RecordBlock limits input)
  recordOrder : records.map (·.descriptor) = descriptors
  rowBudget : (records.map (·.block.message.metadata.rowCount)).sum ≤ limits.totalRows

/-- Place the sole dictionary in physical order while preserving the footer's
record order and the original zero-based record ordinals. -/
def physicalLayout (footer : Dictionary.FileFooter) : List (BlockRole × FileBlock) :=
  let records := footer.records.zipIdx.map fun (block, n) => (BlockRole.record n, block)
  let (before, after) := records.span fun (_, block) => block.offset < footer.dictionary.offset
  before ++ (.dictionary, footer.dictionary) :: after

/-- The limits, checked descriptors and loaded dictionary belong to this
immutable source. Selected reads reuse the same limits and dictionary. -/
structure Index (limits : Limits) (input : KBytes) where
  wireBound : input.len ≤ limits.wireBytes
  span : FileReader.FooterSpan input
  footer : Dictionary.FileFooter
  footerRead : Dictionary.readFileFooter limits.ipc (input.slice span.start span.length) = .ok footer
  schemaEnd : Nat
  fits : FileReader.BlocksFit span.start schemaEnd ((physicalLayout footer).map Prod.snd)
  base : CheckedBlock limits input footer.dictionary
  dictionary : Array (Option String)
  loaded : Stream.Internal.readDictionary limits input
    (footer.dictionary.offset + footer.dictionary.metadataLength) footer.field base.message =
      .ok dictionary.toList
  records : List (RecordBlock limits input)
  recordOrder : records.map (·.descriptor) = footer.records
  rowBudget : (records.map (·.block.message.metadata.rowCount)).sum ≤ limits.totalRows

namespace Internal

def checkLayoutWith {Role Failure : Type} (onEos : Nat → Arrow.Error → Failure)
    (onDescriptor : Role → Nat → Arrow.Error → Failure) (start cursor : Nat) :
    (blocks : List (Role × FileBlock)) →
    Except Failure (PLift (FileReader.BlocksFit start cursor (blocks.map Prod.snd)))
  | [] =>
    if fits : cursor + 8 = start then .ok ⟨fits⟩
    else .error (onEos cursor (.malformed .trailingBytes))
  | (role, block) :: rest => do
    if fits : block.offset = cursor ∧ block.offset % 8 = 0 ∧
        8 ≤ block.metadataLength ∧ block.metadataLength % 8 = 0 ∧
        block.bodyLength % 8 = 0 ∧ block.endOffset ≤ start then
      let suffix ← checkLayoutWith onEos onDescriptor start block.endOffset rest
      return ⟨⟨fits.1, fits.2.1, fits.2.2.1, fits.2.2.2.1, fits.2.2.2.2.1,
        fits.2.2.2.2.2, suffix.down⟩⟩
    else
      throw (onDescriptor role block.offset (.malformed .batchLayout))

def checkLayout := checkLayoutWith OpenError.eos OpenError.descriptor

def checkBlockUsing {Failure : Type} (parse : BatchParser) (onDescriptor : Arrow.Error → Failure)
    (onMessage : Stream.Error → Failure) (limits : Limits) (input : KBytes) (descriptor : FileBlock) :
    Except Failure (CheckedBlock limits input descriptor parse) := do
  match envelope : readEnvelope limits.ipc input descriptor.offset with
  | .error cause => throw (onMessage (.envelope cause))
  | .ok .eos => throw (onDescriptor (.malformed .schemaOrder))
  | .ok (.metadata size) =>
    if extent : 8 + size = descriptor.metadataLength then
      match metadata : parse limits.ipc (input.slice (descriptor.offset + 8) size) with
      | .error cause => throw (onMessage (.metadata cause))
      | .ok message =>
        if bodyLength : message.bodyLength = descriptor.bodyLength then
          have sizeEq : descriptor.metadataLength - 8 = size := by omega
          return ⟨message, by simpa only [sizeEq] using envelope,
            by simpa only [sizeEq] using metadata, bodyLength⟩
        else
          throw (onDescriptor (.malformed .bodyLength))
    else
      throw (onDescriptor (.malformed .metadataLength))

def checkBlockWith {Failure : Type} := checkBlockUsing (Failure := Failure) readBatchMessage

def checkBlock (limits : Limits) (input : KBytes) (role : BlockRole) (descriptor : FileBlock) :
    Except OpenError (CheckedBlock limits input descriptor) :=
  checkBlockWith (.descriptor role descriptor.offset) (.block role descriptor.offset) limits input descriptor

def checkRecords (limits : Limits) (input : KBytes) (field : Field) (ordinal rows : Nat) :
    (descriptors : List FileBlock) →
      Except OpenError {records : List (RecordBlock limits input) //
        records.map (·.descriptor) = descriptors ∧
          (records.map (·.block.message.metadata.rowCount)).sum ≤ rows}
  | [] => .ok ⟨[], rfl, Nat.zero_le rows⟩
  | descriptor :: rest => do
    let block ← checkBlock limits input (.record ordinal) descriptor
    match kind : block.message.kind with
    | .dictionary id delta =>
      throw (.block (.record ordinal) descriptor.offset (Stream.Internal.dictionaryAfterLoad field id delta))
    | .record =>
      if bound : block.message.metadata.rowCount ≤ rows then
        let suffix ← checkRecords limits input field (ordinal + 1)
          (rows - block.message.metadata.rowCount) rest
        have suffixBound := suffix.property.2
        return ⟨⟨descriptor, block, kind⟩ :: suffix.val,
          congrArg (descriptor :: ·) suffix.property.1, by
            simp only [List.map_cons, List.sum_cons]
            omega⟩
      else
        throw (.block (.record ordinal) descriptor.offset .rowLimit)

def openFooter (limits : Limits) (input : KBytes) :
    Except OpenError {_span : FileReader.FooterSpan input // input.len ≤ limits.wireBytes} := do
  if fits : input.len ≤ limits.wireBytes then
    if !Stream.Internal.boundedSource 32 input then throw .sourceRepresentation
    return ⟨← (FileReader.readFooterSpan limits.ipc input).mapError .footer, fits⟩
  else
    throw .wireLimit

def checkSchemaWith {α : Type} [DecidableEq α] (readSchema : Arrow.Limits → KBytes → Except Arrow.Error α)
    (limits : Limits) (input : KBytes) (footerStart : Nat) (expected : α) : Except OpenError Nat := do
  let .metadata size ← (readEnvelope limits.ipc input 8).mapError .schema
    | throw (.schema (.malformed .schemaOrder))
  let schemaEnd := 16 + size
  if schemaEnd + 8 > footerStart then throw (.schema (.malformed .truncated))
  let fields ← (readSchema limits.ipc (input.slice 16 size)).mapError .schema
  if fields ≠ expected then throw (.schema (.malformed .schemaOrder))
  return schemaEnd

def checkSchema := checkSchemaWith Dictionary.readSchema

def checkEos (limits : Limits) (input : KBytes) (footerStart : Nat) : Except OpenError Unit := do
  let eos := footerStart - 8
  let .eos ← (readEnvelope limits.ipc input eos).mapError (.eos eos)
    | throw (.eos eos (.malformed .trailingBytes))
  return ()

end Internal

/-- Validate the whole index and charge the declared row counts before
decoding the base. A file has exactly one full dictionary and no updates. -/
def readIndex (limits : Limits) (input : KBytes) : Except OpenError (Index limits input) := do
  let ⟨span, wireBound⟩ ← Internal.openFooter limits input
  match footerRead : Dictionary.readFileFooter limits.ipc (input.slice span.start span.length) with
  | .error cause => throw (.footer cause)
  | .ok footer =>
    let schemaEnd ← Internal.checkSchema limits input span.start footer.field
    let fits ← Internal.checkLayout span.start schemaEnd (physicalLayout footer)
    Internal.checkEos limits input span.start
    let base ← Internal.checkBlock limits input .dictionary footer.dictionary
    let records ← Internal.checkRecords limits input footer.field 0 limits.totalRows footer.records
    let offset := footer.dictionary.offset
    match loaded : Stream.Internal.readDictionary limits input
        (offset + footer.dictionary.metadataLength) footer.field base.message with
    | .error cause => throw (.block .dictionary offset cause)
    | .ok dictionary =>
      return ⟨wireBound, span, footer, footerRead, schemaEnd, fits.down, base,
        dictionary.toArray, by simpa only [List.toList_toArray] using loaded,
        records.val, records.property.1, records.property.2⟩

def Index.recordIndex {limits : Limits} {input : KBytes} (index : Index limits input) :
    RecordIndex limits input index.footer.field index.footer.records :=
  ⟨index.span.source, index.dictionary, index.records, index.recordOrder, index.rowBudget⟩

def RecordIndex.readRecord {limits : Limits} {input : KBytes} {field : Field}
    {descriptors : List FileBlock} (index : RecordIndex limits input field descriptors)
    (record : RecordBlock limits input) : Except BatchError Stream.Batch :=
  let descriptor := record.descriptor
  (Stream.Internal.readRecord limits input (descriptor.offset + descriptor.metadataLength)
    field index.dictionary limits.totalRows record.block.message).mapError (BatchError.mk descriptor.offset)

def Index.readRecord {limits : Limits} {input : KBytes} (index : Index limits input)
    (record : RecordBlock limits input) : Except BatchError Stream.Batch :=
  index.recordIndex.readRecord record

def RecordIndex.readBatchAt {limits : Limits} {input : KBytes} {field : Field}
    {descriptors : List FileBlock} (index : RecordIndex limits input field descriptors) (n : Nat) :
    Except BatchError (Option Stream.Batch) :=
  index.records[n]?.mapM index.readRecord

/-- An absent index yields none. A malformed selected body or signed index
reports the absolute offset of the record frame. -/
def Index.readBatchAt {limits : Limits} {input : KBytes} (index : Index limits input)
    (n : Nat) : Except BatchError (Option Stream.Batch) :=
  index.recordIndex.readBatchAt n

namespace Internal

def observePrefix {α ε β : Type} (read : α → Except ε β) : List α → List β × Option ε
  | [] => ([], none)
  | record :: rest =>
    match read record with
    | .error cause => ([], some cause)
    | .ok batch =>
      let suffix := observePrefix read rest
      (batch :: suffix.1, suffix.2)

def observeRecords {α : Type} (read : α → Except BatchError Stream.Batch) (records : List α) : Observation :=
  let result := observePrefix read records
  ⟨result.1, result.2⟩

end Internal

def RecordIndex.observe {limits : Limits} {input : KBytes} {field : Field}
    {descriptors : List FileBlock} (index : RecordIndex limits input field descriptors) : Observation :=
  Internal.observeRecords index.readRecord index.records

/-- Observe values in footer record order, retaining the complete prefix.
A failure's ordinal is the length of that prefix, counting empty batches. -/
def Index.observe {limits : Limits} {input : KBytes} (index : Index limits input) : Observation :=
  index.recordIndex.observe

end Silmaril.Formats.Arrow.Dictionary.File
