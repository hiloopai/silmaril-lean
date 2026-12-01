module

public import Silmaril.Formats.Arrow.Dictionary.File.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Defs
import Init.Data.List.Sort.Basic
import Init.Omega

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Many

open _root_.Silmaril.Formats.Arrow.Dictionary.Stream (DictionaryValues)
open Stream.Many (Bases Batch)

structure Limits where
  file : File.Limits := {}
  /-- Total padded dictionary body bytes across all bases. -/
  dictionaryBytes : Nat := 64 * 1024 * 1024
  /-- Shared schema, layout, dictionary and record work. -/
  work : Nat := 8 * 1024 * 1024
  deriving Repr

inductive BlockRole where
  | dictionary (ordinal : Nat)
  | record (ordinal : Nat)
  deriving DecidableEq, Repr

inductive BlockError where
  | descriptor (cause : Arrow.Error)
  | message (cause : Stream.Error)
  | unknownId (id : Int)
  | duplicateBase (id : Int)
  | recordExpected
  | dictionaryBytesLimit
  | workLimit
  deriving DecidableEq, Repr

inductive OpenError where
  | file (cause : File.OpenError)
  | duplicateId (id : Int)
  | missingBase (id : Int)
  | workLimit
  | block (role : BlockRole) (offset : Nat) (cause : BlockError)
  deriving DecidableEq, Repr

structure BatchError where
  offset : Nat
  cause : Stream.Many.Error
  deriving DecidableEq, Repr

structure Observation where
  batches : List Batch
  failure : Option BatchError
  deriving DecidableEq, Repr

def narrow (limits : Limits) (width : Nat) : File.Limits :=
  { limits.file with ipc.fields := width }

def taggedBlocksOf (dictionaries records : List FileBlock) : List (BlockRole × FileBlock) :=
  (dictionaries.zipIdx.map fun (block, i) => (.dictionary i, block)) ++
    (records.zipIdx.map fun (block, i) => (.record i, block))

def taggedBlocks (footer : ManyFileFooter) : List (BlockRole × FileBlock) :=
  taggedBlocksOf footer.dictionaries footer.records

/-- Use physical order for extent validation. Keep the original footer
ordinals in both lists, even when a record precedes its dictionary. -/
def physicalLayoutOf (dictionaries records : List FileBlock) : List (BlockRole × FileBlock) :=
  (taggedBlocksOf dictionaries records).mergeSort fun a b => a.2.offset ≤ b.2.offset

def physicalLayout (footer : ManyFileFooter) : List (BlockRole × FileBlock) :=
  physicalLayoutOf footer.dictionaries footer.records

structure BaseBlock (limits : File.Limits) (input : KBytes) (parse : BatchParser := readBatchMessage) where
  descriptor : FileBlock
  block : CheckedBlock limits input descriptor parse
  id : Int
  kind : block.message.kind = .dictionary id false

inductive BasesDecoded {limits : File.Limits} {input : KBytes} :
    List (BaseBlock limits input) → Bases → Prop
  | nil : BasesDecoded [] []
  | cons {base rest column tail}
      (decoded : Stream.Internal.readColumn limits input
        (base.descriptor.offset + base.descriptor.metadataLength) base.block.message
        Stream.Internal.valueField = .ok column)
      (more : BasesDecoded rest tail) :
      BasesDecoded (base :: rest) ((base.id, column.map Stream.utf8?) :: tail)

/-- The checked file framing is shared by the strict and append-only profiles. -/
structure Layout (limits : Limits) (input : KBytes) (span : FileReader.FooterSpan input)
    (footer : ManyFileFooter) where
  schemaEnd : Nat
  schemaRead : File.Internal.checkSchemaWith readDictionaryFields limits.file input span.start footer.fields =
    .ok schemaEnd
  fits : FileReader.BlocksFit span.start schemaEnd ((physicalLayout footer).map Prod.snd)
  work : Nat

structure RecordIndex (limits : File.Limits) (input : KBytes) (fields : List Field) (bases : Bases)
    (descriptors : List FileBlock) where
  source : input.wf = true
  bindings : Stream.Many.Internal.Bindings
  bindingRead : Stream.Many.Internal.bindFields bases fields = .ok bindings
  records : List (RecordBlock limits input)
  recordOrder : records.map (·.descriptor) = descriptors
  rowBudget : (records.map (·.block.message.metadata.rowCount)).sum ≤ limits.totalRows

structure Index (limits : Limits) (input : KBytes) where
  wireBound : input.len ≤ limits.file.wireBytes
  span : FileReader.FooterSpan input
  footer : ManyFileFooter
  footerRead : Dictionary.readManyFileFooter limits.file.ipc (input.slice span.start span.length) = .ok footer
  schemaEnd : Nat
  schemaRead : File.Internal.checkSchemaWith readDictionaryFields limits.file input span.start footer.fields =
    .ok schemaEnd
  fits : FileReader.BlocksFit span.start schemaEnd ((physicalLayout footer).map Prod.snd)
  baseBlocks : List (BaseBlock (narrow limits footer.fields.length) input)
  baseOrder : baseBlocks.map (·.descriptor) = footer.dictionaries
  bases : Bases
  decoded : BasesDecoded baseBlocks bases
  bindings : Stream.Many.Internal.Bindings
  bindingRead : Stream.Many.Internal.bindFields bases footer.fields = .ok bindings
  records : List (RecordBlock (narrow limits footer.fields.length) input)
  recordOrder : records.map (·.descriptor) = footer.records
  rowBudget : (records.map (·.block.message.metadata.rowCount)).sum ≤ limits.file.totalRows

namespace Internal

open Stream.Many.Internal (baseFrameWork bindingWork recordFrameWork schemaWork)

def layoutWork (frames : Nat) : Nat :=
  frames * (4 + 2 * frames.log2) + 1

def firstDuplicate : List Field → Option Int
  | [] => none
  | field :: rest =>
    if rest.any (fun later => later.id == field.id) then some field.id
    else firstDuplicate rest

structure LayoutFor {α : Type} [DecidableEq α]
    (readSchema : Arrow.Limits → KBytes → Except Arrow.Error (List α))
    (limits : Limits) (input : KBytes) (span : FileReader.FooterSpan input)
    (fields : List α) (dictionaries records : List FileBlock) where
  schemaEnd : Nat
  schemaRead : File.Internal.checkSchemaWith readSchema limits.file input span.start fields = .ok schemaEnd
  fits : FileReader.BlocksFit span.start schemaEnd ((physicalLayoutOf dictionaries records).map Prod.snd)
  work : Nat

def checkLayoutFor {α : Type} [DecidableEq α]
    (readSchema : Arrow.Limits → KBytes → Except Arrow.Error (List α))
    (limits : Limits) (input : KBytes) (span : FileReader.FooterSpan input)
    (fields : List α) (dictionaryFields : List Field) (dictionaries records : List FileBlock) :
    Except OpenError (LayoutFor readSchema limits input span fields dictionaries records) := do
  let structuralWork := schemaWork fields.length + layoutWork (dictionaries.length + records.length)
  if structuralWork > limits.work then throw .workLimit
  if let some id := firstDuplicate dictionaryFields then throw (.duplicateId id)
  match schemaRead : File.Internal.checkSchemaWith readSchema limits.file input span.start fields with
  | .error cause => throw (.file cause)
  | .ok schemaEnd =>
    let fits ← File.Internal.checkLayoutWith (fun offset cause => .file (.eos offset cause))
      (fun role offset cause => .block role offset (.descriptor cause))
      span.start schemaEnd (physicalLayoutOf dictionaries records)
    (File.Internal.checkEos limits.file input span.start).mapError .file
    return ⟨schemaEnd, schemaRead, fits.down, limits.work - structuralWork⟩

def checkLayout (limits : Limits) (input : KBytes) (span : FileReader.FooterSpan input)
    (footer : ManyFileFooter) : Except OpenError (Layout limits input span footer) := do
  let layout ← checkLayoutFor readDictionaryFields limits input span footer.fields footer.fields
    footer.dictionaries footer.records
  return ⟨layout.schemaEnd, layout.schemaRead, layout.fits, layout.work⟩

def checkBlockUsing (parse : BatchParser) (limits : File.Limits) (input : KBytes) (role : BlockRole)
    (descriptor : FileBlock) : Except OpenError (CheckedBlock limits input descriptor parse) := do
  let refuse := OpenError.block role descriptor.offset
  let block ← File.Internal.checkBlockUsing parse (refuse ∘ .descriptor) (refuse ∘ .message)
    limits input descriptor
  if block.message.bodyLength > limits.ipc.bodyBytes then
    throw (refuse (.message (.body (.limit .bodyBytes))))
  return block

def checkBlock := checkBlockUsing readBatchMessage

structure BaseBudget where
  bytes : Nat
  entries : Nat
  work : Nat

structure BasePass (limits : File.Limits) (input : KBytes) (parse : BatchParser := readBatchMessage) where
  blocks : List (BaseBlock limits input parse)
  budget : BaseBudget

/-- Check all dictionary headers, coverage by schema ID and aggregate
budgets before decoding any dictionary body. -/
def checkBasesUsing (parse : BatchParser) (limits : File.Limits) (input : KBytes) (fields : List Field) :
    Nat → List Field → BaseBudget → (descriptors : List FileBlock) →
      Except OpenError {pass : BasePass limits input parse // pass.blocks.map (·.descriptor) = descriptors}
  | _, pending, budget, [] =>
    match pending with
    | field :: _ => .error (.missingBase field.id)
    | [] => .ok ⟨⟨[], budget⟩, rfl⟩
  | ordinal, pending, budget, descriptor :: rest => do
    let role := BlockRole.dictionary ordinal
    let refuse := OpenError.block role descriptor.offset
    let frameWork := baseFrameWork limits.ipc.fields
    if frameWork > budget.work then throw (refuse .workLimit)
    let block ← checkBlockUsing parse limits input role descriptor
    match kind : block.message.kind with
    | .record => throw (refuse (.message .missingDictionary))
    | .dictionary _ true => throw (refuse (.message .delta))
    | .dictionary id false =>
      if !(pending.any (fun field => field.id == id)) then
        throw (refuse (if fields.any (fun field => field.id == id) then .duplicateBase id else .unknownId id))
      let count := block.message.metadata.rowCount
      let bytes := block.message.bodyLength
      if bytes > budget.bytes then throw (refuse .dictionaryBytesLimit)
      if count > budget.entries then throw (refuse (.message .entryLimit))
      if frameWork + count > budget.work then throw (refuse .workLimit)
      let next := ⟨budget.bytes - bytes, budget.entries - count, budget.work - (frameWork + count)⟩
      let suffix ← checkBasesUsing parse limits input fields (ordinal + 1) (pending.filter (·.id != id)) next rest
      return ⟨⟨⟨descriptor, block, id, kind⟩ :: suffix.val.blocks, suffix.val.budget⟩,
        congrArg (descriptor :: ·) suffix.property⟩

def checkBases := checkBasesUsing readBatchMessage

def checkRecordsUsing (parse : BatchParser) (limits : File.Limits) (input : KBytes) (perRow : Nat) (ordinal rows work : Nat) :
    (descriptors : List FileBlock) →
      Except OpenError {checked : List (RecordBlock limits input parse) × Nat //
        checked.1.map (·.descriptor) = descriptors ∧
          (checked.1.map (·.block.message.metadata.rowCount)).sum ≤ rows}
  | [] => .ok ⟨([], work), rfl, Nat.zero_le rows⟩
  | descriptor :: rest => do
    let role := BlockRole.record ordinal
    let refuse := OpenError.block role descriptor.offset
    let frameWork := recordFrameWork limits.ipc.fields
    if frameWork > work then throw (refuse .workLimit)
    let block ← checkBlockUsing parse limits input role descriptor
    match kind : block.message.kind with
    | .dictionary _ _ => throw (refuse .recordExpected)
    | .record =>
      let count := block.message.metadata.rowCount
      let cost := frameWork + perRow * count
      if bound : count ≤ rows then
        if cost > work then throw (refuse .workLimit)
        let suffix ← checkRecordsUsing parse limits input perRow (ordinal + 1) (rows - count) (work - cost) rest
        have suffixBound := suffix.property.2
        return ⟨(⟨descriptor, block, kind⟩ :: suffix.val.1, suffix.val.2), congrArg (descriptor :: ·) suffix.property.1, by
          simp only [List.map_cons, List.sum_cons]
          omega⟩
      else
        throw (refuse (.message .rowLimit))

def checkRecordsWith (limits : File.Limits) (input : KBytes) (perRow ordinal rows work : Nat)
    (descriptors : List FileBlock) :
    Except OpenError {records : List (RecordBlock limits input) //
      records.map (·.descriptor) = descriptors ∧
        (records.map (·.block.message.metadata.rowCount)).sum ≤ rows} :=
  (checkRecordsUsing readBatchMessage limits input perRow ordinal rows work descriptors).map fun checked =>
    ⟨checked.val.1, checked.property⟩

def checkRecords (limits : File.Limits) (input : KBytes) (ordinal rows work : Nat)
    (descriptors : List FileBlock) :=
  checkRecordsWith limits input limits.ipc.fields ordinal rows work descriptors

def loadBases {limits : File.Limits} {input : KBytes} (ordinal : Nat) :
    (blocks : List (BaseBlock limits input)) → Except OpenError {bases : Bases // BasesDecoded blocks bases}
  | [] => .ok ⟨[], .nil⟩
  | base :: rest => do
    let descriptor := base.descriptor
    match decoded : Stream.Internal.readColumn limits input (descriptor.offset + descriptor.metadataLength)
        base.block.message Stream.Internal.valueField with
    | .error cause => throw (.block (.dictionary ordinal) descriptor.offset (.message cause))
    | .ok column =>
      let suffix ← loadBases (ordinal + 1) rest
      return ⟨(base.id, column.map Stream.utf8?) :: suffix.val, .cons decoded suffix.property⟩

structure Frames (limits : Limits) (input : KBytes) (width : Nat) (dictionaries records : List FileBlock) where
  baseBlocks : List (BaseBlock (narrow limits width) input)
  baseOrder : baseBlocks.map (·.descriptor) = dictionaries
  bases : Bases
  decoded : BasesDecoded baseBlocks bases
  recordBlocks : List (RecordBlock (narrow limits width) input)
  recordOrder : recordBlocks.map (·.descriptor) = records
  rowBudget : (recordBlocks.map (·.block.message.metadata.rowCount)).sum ≤ limits.file.totalRows

structure FrameHeaders (limits : Limits) (input : KBytes) (width : Nat)
    (dictionaries records : List FileBlock) (parse : BatchParser := readBatchMessage) where
  baseBlocks : List (BaseBlock (narrow limits width) input parse)
  baseOrder : baseBlocks.map (·.descriptor) = dictionaries
  recordBlocks : List (RecordBlock (narrow limits width) input parse)
  recordOrder : recordBlocks.map (·.descriptor) = records
  rowBudget : (recordBlocks.map (·.block.message.metadata.rowCount)).sum ≤ limits.file.totalRows

/-- Validate both footer vectors and debit all structural, dictionary and
record budgets before loading any base bodies. -/
def checkFrameHeadersUsing (parse : BatchParser) (limits : Limits) (input : KBytes) (width perRow : Nat) (fields : List Field)
    (work : Nat) (dictionaries records : List FileBlock) :
    Except OpenError (FrameHeaders limits input width dictionaries records parse × Nat) := do
  let narrowLimits := narrow limits width
  let pass ← checkBasesUsing parse narrowLimits input fields 0 fields
    ⟨limits.dictionaryBytes, limits.file.entries, work⟩ dictionaries
  let budget := pass.val.budget
  let bindingsWork := bindingWork width (limits.file.entries - budget.entries)
  if bindingsWork > budget.work then throw .workLimit
  let checked ← checkRecordsUsing parse narrowLimits input perRow 0 limits.file.totalRows
    (budget.work - bindingsWork) records
  return (⟨pass.val.blocks, pass.property, checked.val.1, checked.property.1, checked.property.2⟩, checked.val.2)

def checkFrameHeaders (limits : Limits) (input : KBytes) (width perRow : Nat) (fields : List Field)
    (work : Nat) (dictionaries records : List FileBlock) :
    Except OpenError (FrameHeaders limits input width dictionaries records) :=
  (checkFrameHeadersUsing readBatchMessage limits input width perRow fields work dictionaries records).map Prod.fst

def checkFramesWith (limits : Limits) (input : KBytes) (width perRow : Nat) (fields : List Field)
    (work : Nat) (dictionaries records : List FileBlock) :
    Except OpenError (Frames limits input width dictionaries records) := do
  let headers ← checkFrameHeaders limits input width perRow fields work dictionaries records
  let bases ← loadBases 0 headers.baseBlocks
  return ⟨headers.baseBlocks, headers.baseOrder, bases.val, bases.property, headers.recordBlocks,
    headers.recordOrder, headers.rowBudget⟩

def checkFrames (limits : Limits) (input : KBytes) (width : Nat) (fields : List Field)
    (work : Nat) (dictionaries records : List FileBlock) :
    Except OpenError (Frames limits input width dictionaries records) :=
  checkFramesWith limits input width width fields work dictionaries records

end Internal

/-- Open an uncompressed V5 dictionary file. Validate both block vectors
before loading any base. Record bodies are decoded only on a selected read. -/
def readIndex (limits : Limits) (input : KBytes) : Except OpenError (Index limits input) := do
  let ⟨span, wireBound⟩ ← (File.Internal.openFooter limits.file input).mapError .file
  match footerRead : Dictionary.readManyFileFooter limits.file.ipc (input.slice span.start span.length) with
  | .error cause => throw (.file (.footer cause))
  | .ok footer =>
    let width := footer.fields.length
    let layout ← Internal.checkLayout limits input span footer
    let frames ← Internal.checkFrames limits input width footer.fields layout.work footer.dictionaries footer.records
    match bindingRead : Stream.Many.Internal.bindFields frames.bases footer.fields with
    | .error (.missingBase id) => throw (.missingBase id)
    | .error _ => throw (.file (.schema (.malformed .batchLayout)))
    | .ok bindings =>
      return ⟨wireBound, span, footer, footerRead, layout.schemaEnd, layout.schemaRead, layout.fits,
        frames.baseBlocks, frames.baseOrder, frames.bases, frames.decoded, bindings, bindingRead,
        frames.recordBlocks, frames.recordOrder, frames.rowBudget⟩

def Index.recordIndex {limits : Limits} {input : KBytes} (index : Index limits input) :
    RecordIndex (narrow limits index.footer.fields.length) input index.footer.fields index.bases index.footer.records :=
  ⟨index.span.source, index.bindings, index.bindingRead, index.records, index.recordOrder, index.rowBudget⟩

def RecordIndex.readRecord {limits : File.Limits} {input : KBytes} {fields : List Field}
    {bases : Bases} {descriptors : List FileBlock} (index : RecordIndex limits input fields bases descriptors)
    (record : RecordBlock limits input) : Except BatchError Batch :=
  let descriptor := record.descriptor
  (Stream.Many.Internal.decodeRecord limits input (descriptor.offset + descriptor.metadataLength)
    fields index.bindings record.block.message).mapError (BatchError.mk descriptor.offset)

def RecordIndex.readBatchAt {limits : File.Limits} {input : KBytes} {fields : List Field}
    {bases : Bases} {descriptors : List FileBlock} (index : RecordIndex limits input fields bases descriptors)
    (n : Nat) : Except BatchError (Option Batch) :=
  index.records[n]?.mapM index.readRecord

def RecordIndex.observe {limits : File.Limits} {input : KBytes} {fields : List Field}
    {bases : Bases} {descriptors : List FileBlock} (index : RecordIndex limits input fields bases descriptors) :
    Observation :=
  let result := File.Internal.observePrefix index.readRecord index.records
  ⟨result.1, result.2⟩

def Index.readRecord {limits : Limits} {input : KBytes} (index : Index limits input)
    (record : RecordBlock (narrow limits index.footer.fields.length) input) : Except BatchError Batch :=
  index.recordIndex.readRecord record

/-- Read the selected record in footer order, including when earlier
record bodies fail. An absent index yields none. -/
def Index.readBatchAt {limits : Limits} {input : KBytes} (index : Index limits input) (n : Nat) :
    Except BatchError (Option Batch) :=
  index.recordIndex.readBatchAt n

/-- Read footer records in order and retain the prefix before the first error. -/
def Index.observe {limits : Limits} {input : KBytes} (index : Index limits input) : Observation :=
  index.recordIndex.observe

end Silmaril.Formats.Arrow.Dictionary.File.Many
