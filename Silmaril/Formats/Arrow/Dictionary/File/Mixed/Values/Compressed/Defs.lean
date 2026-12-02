module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Defs

/-! Indexed typed files with a codec-specific body planner and expander.
Physical extents are checked in physical order. Bases and records use the
original footer vectors. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed

open Stream.Mixed.Values (Bases Batch TypedColumn baseField dictionaryFields rowWork)
open Stream.Mixed.Values.Compressed.Internal (layoutFields workBeforeExpansion)
open Many (narrow)

structure Profile (Allowance Buffer Error : Type) where
  schema : Arrow.Limits → KBytes → Except Arrow.Error (Bool × List MixedValueField)
  footer : Arrow.Limits → KBytes → Except Arrow.Error Lz4MixedValueFileFooter
  parse : File.BatchParser
  expand : Arrow.Limits → KBytes → List Arrow.Field → FileBlock → BatchMessage → Allowance →
    Except Error (List Buffer)
  bytes : Buffer → KBytes
  typedError : Stream.Mixed.Values.Error → Error

structure Reservation (Allowance Error Budget OpenError : Type) where
  initial : Nat → Budget
  fileError : Values.OpenError → OpenError
  bodyError : Many.BlockRole → Nat → Error → OpenError
  reserve : Arrow.Limits → KBytes → List Arrow.Field → Many.BlockRole → FileBlock → BatchMessage → Budget →
    Except OpenError (Except Error Allowance × Budget)

structure BatchError (Error : Type) where
  offset : Nat
  cause : Error
  deriving DecidableEq, Repr

structure Observation (Error : Type) where
  batches : List Batch
  failure : Option (BatchError Error)
  deriving DecidableEq, Repr

namespace Internal

variable {α β ε γ ζ : Type}

def readSchema (parse : Arrow.Limits → KBytes → Except Arrow.Error (Bool × List MixedValueField))
    (expected : Bool) (ipc : Arrow.Limits) (bytes : KBytes) : Except Arrow.Error (List MixedValueField) := do
  let (advertised, fields) ← parse ipc bytes
  if advertised ≠ expected then throw (.malformed .schemaOrder)
  return fields

/-- The opening and selected-read scans each charge the padded metadata,
physical body and descriptor count. -/
def reserveFixed (physicalError workError : Nat → Nat → ζ) (descriptor : FileBlock)
    (message : BatchMessage) (physical work : Nat) : Except ζ Nat := do
  let scan := workBeforeExpansion 0 (descriptor.metadataLength - 8) message
  if descriptor.bodyLength > physical then throw (physicalError descriptor.bodyLength physical)
  if 2 * scan > work then throw (workError (2 * scan) work)
  return scan

structure PlannedBase (parse : File.BatchParser) (α : Type) (kinds : List (Int × Arrow.FieldType)) (limits : File.Limits) (input : KBytes) where
  original : Many.BaseBlock limits input parse
  kind : Arrow.FieldType
  declared : kinds.lookup original.id = some kind
  allowance : α

structure PlannedRecord (parse : File.BatchParser) (α ε : Type) (limits : File.Limits) (input : KBytes) where
  original : File.RecordBlock limits input parse
  allowance : Except ε α

def reserveBases {parse : File.BatchParser} {frameLimits : File.Limits} {input : KBytes}
    (policy : Reservation α ε γ ζ)
    (kinds : List (Int × Arrow.FieldType)) (ordinal : Nat) (budget : γ) :
    (blocks : List (Many.BaseBlock frameLimits input parse)) →
      Except ζ ({plans : List (PlannedBase parse α kinds frameLimits input) //
        plans.map (·.original) = blocks} × γ)
  | [] => .ok (⟨[], rfl⟩, budget)
  | base :: rest => do
    let role := Many.BlockRole.dictionary ordinal
    match declared : kinds.lookup base.id with
    | none => throw (policy.fileError (.block role base.descriptor.offset (.unknownId base.id)))
    | some kind =>
      let (prepared, next) ← policy.reserve frameLimits.ipc input [baseField kind] role
        base.descriptor base.block.message budget
      let allowance ← prepared.mapError (policy.bodyError role base.descriptor.offset)
      let (tail, remaining) ← reserveBases policy kinds (ordinal + 1) next rest
      return (⟨⟨base, kind, declared, allowance⟩ :: tail.val, congrArg (base :: ·) tail.property⟩, remaining)

def reserveRecords {parse : File.BatchParser} {frameLimits : File.Limits} {input : KBytes}
    (policy : Reservation α ε γ ζ) (fields : List Arrow.Field)
    (ordinal : Nat) (budget : γ) :
    (blocks : List (File.RecordBlock frameLimits input parse)) →
      Except ζ {plans : List (PlannedRecord parse α ε frameLimits input) // plans.map (·.original) = blocks}
  | [] => .ok ⟨[], rfl⟩
  | record :: rest => do
    let (prepared, next) ← policy.reserve frameLimits.ipc input fields (.record ordinal)
      record.descriptor record.block.message budget
    let tail ← reserveRecords policy fields (ordinal + 1) next rest
    return ⟨⟨record, prepared⟩ :: tail.val, congrArg (record :: ·) tail.property⟩

def readDictionary (profile : Profile α β ε) (ipc : Arrow.Limits) (input : KBytes)
    (kind : Arrow.FieldType) (descriptor : FileBlock) (message : BatchMessage) (allowance : α) :
    Except ε TypedColumn := do
  let buffers ← profile.expand ipc input [baseField kind] descriptor message allowance
  Stream.Mixed.Values.Compressed.Internal.decodeBase profile.bytes profile.typedError kind message.metadata.nodes buffers

def readBase {frameLimits : File.Limits} {input : KBytes} {kinds : List (Int × Arrow.FieldType)}
    (profile : Profile α β ε) (base : PlannedBase profile.parse α kinds frameLimits input) : Except ε TypedColumn :=
  readDictionary profile frameLimits.ipc input base.kind base.original.descriptor base.original.block.message base.allowance

inductive BasesDecoded (profile : Profile α β ε) {kinds : List (Int × Arrow.FieldType)}
    {frameLimits : File.Limits} {input : KBytes} :
    List (PlannedBase profile.parse α kinds frameLimits input) → Bases → Prop where
  | nil : BasesDecoded profile [] []
  | cons {base rest values tail} (decoded : readBase profile base = .ok values)
      (suffix : BasesDecoded profile rest tail) :
      BasesDecoded profile (base :: rest) ((base.original.id, values) :: tail)

def loadBases {frameLimits : File.Limits} {input : KBytes} {kinds : List (Int × Arrow.FieldType)}
    (profile : Profile α β ε) (onError : Many.BlockRole → Nat → ε → ζ) (ordinal : Nat) :
    (plans : List (PlannedBase profile.parse α kinds frameLimits input)) →
      Except ζ {bases : Bases // BasesDecoded profile plans bases}
  | [] => .ok ⟨[], .nil⟩
  | base :: rest =>
    match decoded : readBase profile base with
    | .error cause => .error (onError (.dictionary ordinal) base.original.descriptor.offset cause)
    | .ok column => do
      let tail ← loadBases profile onError (ordinal + 1) rest
      return ⟨(base.original.id, column) :: tail.val, .cons decoded tail.property⟩

end Internal

variable {α β ε γ ζ : Type}

structure Index (profile : Profile α β ε) (limits : Values.Limits) (input : KBytes) where
  wireBound : input.len ≤ limits.file.wireBytes
  span : FileReader.FooterSpan input
  footer : Lz4MixedValueFileFooter
  footerRead : profile.footer limits.file.ipc (input.slice span.start span.length) = .ok footer
  layout : Many.Internal.LayoutFor (Internal.readSchema profile.schema footer.compressedBody) limits input span footer.fields
    footer.dictionaries footer.records
  basePlans : List (Internal.PlannedBase profile.parse α (Values.Internal.declarations footer.fields)
    (narrow limits footer.fields.length) input)
  baseOrder : basePlans.map (·.original.descriptor) = footer.dictionaries
  bases : Bases
  decoded : Internal.BasesDecoded profile basePlans bases
  bindings : {bindings : List (Stream.Mixed.Values.Internal.Binding bases) //
    bindings.map Stream.Mixed.Values.Internal.Binding.field = footer.fields}
  records : List (Internal.PlannedRecord profile.parse α ε (narrow limits footer.fields.length) input)
  recordOrder : records.map (·.original.descriptor) = footer.records
  rowBudget : (records.map (·.original.block.message.metadata.rowCount)).sum ≤ limits.file.totalRows

structure Opened (profile : Profile α β ε) (limits : Values.Limits) (input : KBytes) where
  wireBound : input.len ≤ limits.file.wireBytes
  span : FileReader.FooterSpan input
  footer : Lz4MixedValueFileFooter
  footerRead : profile.footer limits.file.ipc (input.slice span.start span.length) = .ok footer
  layout : Many.Internal.LayoutFor (Internal.readSchema profile.schema footer.compressedBody) limits input span footer.fields
    footer.dictionaries footer.records

/-- Normalize and compare both schemas, and check original descriptor
extents in physical order before any lifecycle or body checks. -/
def openLayout (profile : Profile α β ε) (policy : Reservation α ε γ ζ)
    (limits : Values.Limits) (input : KBytes) : Except ζ (Opened profile limits input) := do
  let ⟨span, wireBound⟩ ← (File.Internal.openFooter limits.file input).mapError (policy.fileError ∘ .file)
  match footerRead : profile.footer limits.file.ipc (input.slice span.start span.length) with
  | .error cause => throw (policy.fileError (.file (.footer cause)))
  | .ok footer =>
    let layout ← (Many.Internal.checkLayoutFor (Internal.readSchema profile.schema footer.compressedBody) limits
      input span footer.fields (dictionaryFields footer.fields) footer.dictionaries footer.records).mapError policy.fileError
    return ⟨wireBound, span, footer, footerRead, layout⟩

/-- Check original footer extents and budgets, reserve bounded body expansion,
then load the typed bases. Selected records use their own reserved body. -/
def readIndex (profile : Profile α β ε) (policy : Reservation α ε γ ζ)
    (limits : Values.Limits) (input : KBytes) : Except ζ (Index profile limits input) := do
  let ⟨wireBound, span, footer, footerRead, layout⟩ ← openLayout profile policy limits input
  let dictionaries := dictionaryFields footer.fields
  let (frames, work) ← (Many.Internal.checkFrameHeadersUsing profile.parse limits input
    footer.fields.length (rowWork footer.fields) dictionaries layout.work footer.dictionaries
    footer.records).mapError policy.fileError
  let budget := policy.initial work
  let (plans, remaining) ← Internal.reserveBases policy (Values.Internal.declarations footer.fields)
    0 budget frames.baseBlocks
  let records ← Internal.reserveRecords policy (layoutFields footer.fields)
    0 remaining frames.recordBlocks
  let bases ← Internal.loadBases profile policy.bodyError 0 plans.val
  let bindings ← (Stream.Mixed.Values.Internal.bindFields bases.val footer.fields).mapError fun
    | .stream (.missingBase id) => policy.fileError (.missingBase id)
    | _ => policy.fileError (.file (.schema (.malformed .batchLayout)))
  return ⟨wireBound, span, footer, footerRead, layout, plans.val,
    by
      simpa only [List.map_map, Function.comp_def] using
        (congrArg (List.map (·.descriptor)) plans.property).trans frames.baseOrder,
    bases.val, bases.property, bindings, records.val,
    by
      simpa only [List.map_map, Function.comp_def] using
        (congrArg (List.map (·.descriptor)) records.property).trans frames.recordOrder,
    by
      simpa only [← records.property, List.map_map, Function.comp_def] using frames.rowBudget⟩

structure RecordIndex (profile : Profile α β ε) (limits : Values.Limits) (input : KBytes)
    (footer : Lz4MixedValueFileFooter) (bases : Bases) where
  source : input.wf = true
  bindings : {bindings : List (Stream.Mixed.Values.Internal.Binding bases) //
    bindings.map Stream.Mixed.Values.Internal.Binding.field = footer.fields}
  records : List (Internal.PlannedRecord profile.parse α ε (narrow limits footer.fields.length) input)
  recordOrder : records.map (·.original.descriptor) = footer.records
  rowBudget : (records.map (·.original.block.message.metadata.rowCount)).sum ≤ limits.file.totalRows

def Index.recordIndex {profile : Profile α β ε} {limits : Values.Limits} {input : KBytes}
    (index : Index profile limits input) : RecordIndex profile limits input index.footer index.bases :=
  ⟨index.span.source, index.bindings, index.records, index.recordOrder, index.rowBudget⟩

section

variable {profile : Profile α β ε} {limits : Values.Limits} {input : KBytes}
  {footer : Lz4MixedValueFileFooter} {bases : Bases}

def Internal.decodeRecordUsing (index : RecordIndex profile limits input footer bases)
    (record : Internal.PlannedRecord profile.parse α ε (narrow limits footer.fields.length) input) :
    Except ε Batch := do
  let descriptor := record.original.descriptor
  let message := record.original.block.message
  let allowance ← record.allowance
  let logical ← profile.expand (narrow limits footer.fields.length).ipc input
    (layoutFields footer.fields) descriptor message allowance
  (Stream.Mixed.Values.Internal.readColumnsUsing profile.bytes 0 index.bindings.val message.metadata.nodes logical)
    |>.mapError profile.typedError

def RecordIndex.readRecord (index : RecordIndex profile limits input footer bases)
    (record : Internal.PlannedRecord profile.parse α ε (narrow limits footer.fields.length) input) :
    Except (BatchError ε) Batch :=
  (Internal.decodeRecordUsing index record).mapError (BatchError.mk record.original.descriptor.offset)

def RecordIndex.readBatchAt (index : RecordIndex profile limits input footer bases) (ordinal : Nat) :
    Except (BatchError ε) (Option Batch) :=
  index.records[ordinal]?.mapM index.readRecord

def RecordIndex.observe (index : RecordIndex profile limits input footer bases) : Observation ε :=
  let (batches, failure) := File.Internal.observePrefix index.readRecord index.records
  ⟨batches, failure⟩

def Internal.decodeRecord (index : Index profile limits input)
    (record : Internal.PlannedRecord profile.parse α ε (narrow limits index.footer.fields.length) input) :
    Except ε Batch :=
  Internal.decodeRecordUsing index.recordIndex record

def Index.readRecord (index : Index profile limits input)
    (record : Internal.PlannedRecord profile.parse α ε (narrow limits index.footer.fields.length) input) :
    Except (BatchError ε) Batch :=
  index.recordIndex.readRecord record

def Index.readBatchAt (index : Index profile limits input) (ordinal : Nat) : Except (BatchError ε) (Option Batch) :=
  index.recordIndex.readBatchAt ordinal

def Index.observe (index : Index profile limits input) : Observation ε :=
  index.recordIndex.observe

end

abbrev BodyRelation (α β : Type) :=
  KBytes → List Arrow.Field → FileBlock → BatchMessage → α → List β → Prop

def ExpandSound (profile : Profile α β ε) (wire : BodyRelation α β) : Prop :=
  ∀ {ipc input fields descriptor message allowance logical}, input.wf = true →
    profile.expand ipc input fields descriptor message allowance = .ok logical →
    wire input fields descriptor message allowance logical

def NodeCountSound (bodyWire : BodyRelation α β) : Prop :=
  ∀ {input fields descriptor message allowance logical},
    bodyWire input fields descriptor message allowance logical →
    message.metadata.nodes.length = fields.length

structure BaseWire (profile : Profile α β ε) (wire : BodyRelation α β) {frameLimits : File.Limits} {input : KBytes}
    {kinds : List (Int × Arrow.FieldType)} (base : Internal.PlannedBase profile.parse α kinds frameLimits input)
    (values : TypedColumn) : Prop where
  kind : values.kind = base.kind
  body : ∃ logical,
    wire input [baseField base.kind] base.original.descriptor base.original.block.message
      base.allowance logical ∧
    Stream.Mixed.Values.Compressed.BaseColumnWire profile.bytes base.kind base.original.block.message.metadata.nodes logical values.cells

def RecordIndex.Wire {profile : Profile α β ε} {limits : Values.Limits} {input : KBytes}
    {footer : Lz4MixedValueFileFooter} {bases : Bases} (wire : BodyRelation α β)
    (_index : RecordIndex profile limits input footer bases)
    (record : Internal.PlannedRecord profile.parse α ε (narrow limits footer.fields.length) input)
    (batch : Batch) : Prop :=
  ∃ allowance logical,
    record.allowance = .ok allowance ∧
    wire input (layoutFields footer.fields)
      record.original.descriptor record.original.block.message allowance logical ∧
    Stream.Mixed.Values.ColumnsWireUsing bases profile.bytes footer.fields
      record.original.block.message.metadata.nodes logical batch

structure RecordWire {profile : Profile α β ε} {limits : Values.Limits} {input : KBytes}
    (wire : BodyRelation α β) (index : Index profile limits input)
    (record : Internal.PlannedRecord profile.parse α ε (narrow limits index.footer.fields.length) input) (batch : Batch) : Prop where
  body : RecordIndex.Wire wire index.recordIndex record batch

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed
