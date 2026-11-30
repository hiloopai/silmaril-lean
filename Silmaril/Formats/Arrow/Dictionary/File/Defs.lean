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
structure CheckedBlock (limits : Limits) (input : KBytes) (descriptor : FileBlock) where
  message : BatchMessage
  envelope : readEnvelope limits.ipc input descriptor.offset =
    .ok (.metadata (descriptor.metadataLength - 8))
  metadata : readBatchMessage limits.ipc
    (input.slice (descriptor.offset + 8) (descriptor.metadataLength - 8)) = .ok message
  bodyLength : message.bodyLength = descriptor.bodyLength

structure RecordBlock (limits : Limits) (input : KBytes) where
  descriptor : FileBlock
  block : CheckedBlock limits input descriptor
  kind : block.message.kind = .record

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

def checkLayout (start cursor : Nat) : (blocks : List (BlockRole × FileBlock)) →
    Except OpenError (PLift (FileReader.BlocksFit start cursor (blocks.map Prod.snd)))
  | [] =>
    if fits : cursor + 8 = start then .ok ⟨fits⟩
    else .error (.eos cursor (.malformed .trailingBytes))
  | (role, block) :: rest => do
    if fits : block.offset = cursor ∧ block.offset % 8 = 0 ∧
        8 ≤ block.metadataLength ∧ block.metadataLength % 8 = 0 ∧
        block.bodyLength % 8 = 0 ∧ block.endOffset ≤ start then
      let suffix ← checkLayout start block.endOffset rest
      return ⟨⟨fits.1, fits.2.1, fits.2.2.1, fits.2.2.2.1, fits.2.2.2.2.1,
        fits.2.2.2.2.2, suffix.down⟩⟩
    else
      throw (.descriptor role block.offset (.malformed .batchLayout))

def checkBlock (limits : Limits) (input : KBytes) (role : BlockRole) (descriptor : FileBlock) :
    Except OpenError (CheckedBlock limits input descriptor) := do
  match envelope : readEnvelope limits.ipc input descriptor.offset with
  | .error cause => throw (.block role descriptor.offset (.envelope cause))
  | .ok .eos => throw (.descriptor role descriptor.offset (.malformed .schemaOrder))
  | .ok (.metadata size) =>
    if extent : 8 + size = descriptor.metadataLength then
      match metadata : readBatchMessage limits.ipc (input.slice (descriptor.offset + 8) size) with
      | .error cause => throw (.block role descriptor.offset (.metadata cause))
      | .ok message =>
        if bodyLength : message.bodyLength = descriptor.bodyLength then
          have sizeEq : descriptor.metadataLength - 8 = size := by omega
          return ⟨message, by simpa only [sizeEq] using envelope,
            by simpa only [sizeEq] using metadata, bodyLength⟩
        else
          throw (.descriptor role descriptor.offset (.malformed .bodyLength))
    else
      throw (.descriptor role descriptor.offset (.malformed .metadataLength))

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

end Internal

/-- Validate the whole index and charge the declared row counts before
decoding the base. A file has exactly one full dictionary and no updates. -/
def readIndex (limits : Limits) (input : KBytes) : Except OpenError (Index limits input) := do
  let wireBound : PLift (input.len ≤ limits.wireBytes) ←
    if fits : input.len ≤ limits.wireBytes then pure ⟨fits⟩ else throw .wireLimit
  if !Stream.Internal.boundedSource 32 input then throw .sourceRepresentation
  let span ← (FileReader.readFooterSpan limits.ipc input).mapError .footer
  match footerRead : Dictionary.readFileFooter limits.ipc (input.slice span.start span.length) with
  | .error cause => throw (.footer cause)
  | .ok footer =>
    let .metadata size ← (readEnvelope limits.ipc input 8).mapError .schema
      | throw (.schema (.malformed .schemaOrder))
    let schemaEnd := 16 + size
    if schemaEnd + 8 > span.start then throw (.schema (.malformed .truncated))
    let field ← (Dictionary.readSchema limits.ipc (input.slice 16 size)).mapError .schema
    if field ≠ footer.field then throw (.schema (.malformed .schemaOrder))
    let fits ← Internal.checkLayout span.start schemaEnd (physicalLayout footer)
    let eos := span.start - 8
    let .eos ← (readEnvelope limits.ipc input eos).mapError (.eos eos)
      | throw (.eos eos (.malformed .trailingBytes))
    let base ← Internal.checkBlock limits input .dictionary footer.dictionary
    let records ← Internal.checkRecords limits input field 0 limits.totalRows footer.records
    let offset := footer.dictionary.offset
    match loaded : Stream.Internal.readDictionary limits input
        (offset + footer.dictionary.metadataLength) footer.field base.message with
    | .error cause => throw (.block .dictionary offset cause)
    | .ok dictionary =>
      return ⟨wireBound.down, span, footer, footerRead, schemaEnd, fits.down, base,
        dictionary.toArray, by simpa only [List.toList_toArray] using loaded,
        records.val, records.property.1, records.property.2⟩

def Index.readRecord {limits : Limits} {input : KBytes} (index : Index limits input)
    (record : RecordBlock limits input) : Except BatchError Stream.Batch :=
  let descriptor := record.descriptor
  (Stream.Internal.readRecord limits input (descriptor.offset + descriptor.metadataLength)
    index.footer.field index.dictionary limits.totalRows record.block.message).mapError
      (BatchError.mk descriptor.offset)

/-- An absent index yields none. A malformed selected body or signed index
reports the absolute offset of the record frame. -/
def Index.readBatchAt {limits : Limits} {input : KBytes} (index : Index limits input)
    (n : Nat) : Except BatchError (Option Stream.Batch) :=
  index.records[n]?.mapM index.readRecord

namespace Internal

def observeRecords {α : Type} (read : α → Except BatchError Stream.Batch) :
    List α → Observation
  | [] => ⟨[], none⟩
  | record :: rest =>
    match read record with
    | .error cause => ⟨[], some cause⟩
    | .ok batch =>
      let suffix := observeRecords read rest
      ⟨batch :: suffix.batches, suffix.failure⟩

end Internal

/-- Observe values in footer record order, retaining the complete prefix.
A failure's ordinal is the length of that prefix, counting empty batches. -/
def Index.observe {limits : Limits} {input : KBytes} (index : Index limits input) : Observation :=
  Internal.observeRecords index.readRecord index.records

end Silmaril.Formats.Arrow.Dictionary.File
