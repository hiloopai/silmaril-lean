module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Defs

/-! Indexed V5 typed dictionary files using the same BUFFER/LZ4_FRAME body
profile as the typed stream. Physical extents are checked in physical order.
Dictionary loading and record selection follow the two footer vectors. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4

open Stream.Mixed.Values (Bases Batch TypedColumn baseField dictionaryFields rowWork)
open BodyCompression.Lz4Frame (Expanded Plan)
open Many (narrow)

structure Limits where
  typed : Values.Limits := {}
  body : BodyCompression.Lz4Frame.Limits := {}
  physicalBytes : Nat := 64 * 1024 * 1024
  deriving Repr

inductive BudgetKind where
  | physicalBytes | expandedBytes | work
  deriving DecidableEq, Repr

inductive OpenError where
  | file (cause : Values.OpenError)
  | budget (role : Many.BlockRole) (offset : Nat) (kind : BudgetKind) (charged available : Nat)
  | body (role : Many.BlockRole) (offset : Nat) (cause : Stream.Mixed.Values.Lz4.Error)
  deriving DecidableEq, Repr

structure BatchError where
  offset : Nat
  cause : Stream.Mixed.Values.Lz4.Error
  deriving DecidableEq, Repr

structure Observation where
  batches : List Batch
  failure : Option BatchError
  deriving DecidableEq, Repr

abbrev BaseBlock (limits : File.Limits) (input : KBytes) :=
  Many.BaseBlock limits input readLz4BatchMessage

abbrev RecordBlock (limits : File.Limits) (input : KBytes) :=
  File.RecordBlock limits input readLz4BatchMessage

namespace Internal

open Stream.Mixed.Values.Lz4.Internal (State openBody expandBody workBeforeExpansion)

def readSchema (expected : Bool) (ipc : Arrow.Limits) (bytes : KBytes) :
    Except Arrow.Error (List MixedValueField) := do
  let (advertised, fields) ← readMixedValueLz4Schema ipc bytes
  if advertised ≠ expected then throw (.malformed .schemaOrder)
  return fields

structure Budget where
  physical : Nat
  expanded : Nat
  work : Nat

def Budget.debit (budget : Budget) (physical expanded work : Nat) : Budget :=
  ⟨budget.physical - physical, budget.expanded - expanded, budget.work - work⟩

structure Allowance where
  expanded : Nat
  work : Nat

def Allowance.state (allowance : Allowance) (descriptor : FileBlock) : State :=
  ⟨⟨0, descriptor.offset, allowance.work⟩, descriptor.bodyLength, allowance.expanded⟩

def streamLimits (limits : Limits) : Stream.Mixed.Values.Lz4.Limits :=
  { body := limits.body }

/-- Reserve both prefix scans and the declared expansion before loading any
base or decoding any record. A malformed record plan spends its physical and
structural allowance and is kept as a selected-read error. -/
def reserve (limits : Limits) (ipc : Arrow.Limits) (input : KBytes) (fields : List Arrow.Field)
    (role : Many.BlockRole) (descriptor : FileBlock) (message : BatchMessage) (budget : Budget) :
    Except OpenError (Except Stream.Mixed.Values.Lz4.Error Allowance × Budget) := do
  let refuse := OpenError.budget role descriptor.offset
  let size := descriptor.metadataLength - 8
  let work := workBeforeExpansion 0 size message
  let fixed := 2 * work
  if descriptor.bodyLength > budget.physical then
    throw (refuse .physicalBytes descriptor.bodyLength budget.physical)
  if fixed > budget.work then throw (refuse .work fixed budget.work)
  let bodyLimits := { limits.body with expandedBytes := min budget.expanded (budget.work - fixed) }
  let planned : Except Stream.Mixed.Values.Lz4.Error (List Plan) := do
    let body ← openBody ipc input fields (descriptor.offset + 8 + size) message
    (BodyCompression.Lz4Frame.Internal.prepare bodyLimits message.bodyLength body message.metadata.buffers)
      |>.mapError .buffer
  match planned with
  | .error (.buffer (.expansionLimit charged _)) =>
    if charged > budget.expanded then throw (refuse .expandedBytes charged budget.expanded)
    else throw (refuse .work (fixed + charged) budget.work)
  | .error cause => return (.error cause, budget.debit descriptor.bodyLength 0 fixed)
  | .ok plans =>
    let expanded := (plans.map Plan.expandedLength).sum
    return (.ok ⟨expanded, work + expanded⟩, budget.debit descriptor.bodyLength expanded (fixed + expanded))

structure PlannedBase (kinds : List (Int × Arrow.FieldType)) (limits : File.Limits) (input : KBytes) where
  original : BaseBlock limits input
  kind : Arrow.FieldType
  declared : kinds.lookup original.id = some kind
  allowance : Allowance

structure PlannedRecord (limits : File.Limits) (input : KBytes) where
  original : RecordBlock limits input
  allowance : Except Stream.Mixed.Values.Lz4.Error Allowance

def reserveBases {frameLimits : File.Limits} {input : KBytes} (limits : Limits)
    (kinds : List (Int × Arrow.FieldType)) (ordinal : Nat) (budget : Budget) :
    (blocks : List (BaseBlock frameLimits input)) →
      Except OpenError ({plans : List (PlannedBase kinds frameLimits input) //
        plans.map (·.original) = blocks} × Budget)
  | [] => .ok (⟨[], rfl⟩, budget)
  | base :: rest => do
    let role := Many.BlockRole.dictionary ordinal
    match declared : kinds.lookup base.id with
    | none => throw (.file (.block role base.descriptor.offset (.unknownId base.id)))
    | some kind =>
      let (prepared, next) ← reserve limits frameLimits.ipc input [baseField kind] role
        base.descriptor base.block.message budget
      let allowance ← prepared.mapError (.body role base.descriptor.offset)
      let (tail, remaining) ← reserveBases limits kinds (ordinal + 1) next rest
      return (⟨⟨base, kind, declared, allowance⟩ :: tail.val, congrArg (base :: ·) tail.property⟩, remaining)

def reserveRecords {frameLimits : File.Limits} {input : KBytes} (limits : Limits) (fields : List Arrow.Field)
    (ordinal : Nat) (budget : Budget) :
    (blocks : List (RecordBlock frameLimits input)) →
      Except OpenError {plans : List (PlannedRecord frameLimits input) // plans.map (·.original) = blocks}
  | [] => .ok ⟨[], rfl⟩
  | record :: rest => do
    let (prepared, next) ← reserve limits frameLimits.ipc input fields (.record ordinal)
      record.descriptor record.block.message budget
    let tail ← reserveRecords limits fields (ordinal + 1) next rest
    return ⟨⟨record, prepared⟩ :: tail.val, congrArg (record :: ·) tail.property⟩

def expandBlock (limits : Limits) (ipc : Arrow.Limits) (input : KBytes) (fields : List Arrow.Field)
    (descriptor : FileBlock) (message : BatchMessage) (allowance : Allowance) :
    Except Stream.Mixed.Values.Lz4.Error (List Expanded) :=
  expandBody (streamLimits limits) ipc input fields (allowance.state descriptor) 0
    (descriptor.metadataLength - 8) message

def readBase {frameLimits : File.Limits} {input : KBytes} {kinds : List (Int × Arrow.FieldType)}
    (limits : Limits) (base : PlannedBase kinds frameLimits input) : Except Stream.Mixed.Values.Lz4.Error TypedColumn := do
  let message := base.original.block.message
  let buffers ← expandBlock limits frameLimits.ipc input [baseField base.kind]
    base.original.descriptor message base.allowance
  Stream.Mixed.Values.Lz4.Internal.decodeBase base.kind message.metadata.nodes buffers

inductive BasesDecoded (limits : Limits) {kinds : List (Int × Arrow.FieldType)}
    {frameLimits : File.Limits} {input : KBytes} :
    List (PlannedBase kinds frameLimits input) → Bases → Prop where
  | nil : BasesDecoded limits [] []
  | cons {base rest values tail} (decoded : readBase limits base = .ok values)
      (suffix : BasesDecoded limits rest tail) :
      BasesDecoded limits (base :: rest) ((base.original.id, values) :: tail)

def loadBases {frameLimits : File.Limits} {input : KBytes} {kinds : List (Int × Arrow.FieldType)}
    (limits : Limits) (ordinal : Nat) :
    (plans : List (PlannedBase kinds frameLimits input)) →
      Except OpenError {bases : Bases // BasesDecoded limits plans bases}
  | [] => .ok ⟨[], .nil⟩
  | base :: rest =>
    match decoded : readBase limits base with
    | .error cause => .error (.body (.dictionary ordinal) base.original.descriptor.offset cause)
    | .ok column => do
      let tail ← loadBases limits (ordinal + 1) rest
      return ⟨(base.original.id, column) :: tail.val, .cons decoded tail.property⟩

end Internal

structure Index (limits : Limits) (input : KBytes) where
  wireBound : input.len ≤ limits.typed.file.wireBytes
  span : FileReader.FooterSpan input
  footer : Lz4MixedValueFileFooter
  footerRead : readLz4MixedValueFileFooter limits.typed.file.ipc (input.slice span.start span.length) = .ok footer
  layout : Many.Internal.LayoutFor (Internal.readSchema footer.compressedBody) limits.typed input span footer.fields
    footer.dictionaries footer.records
  basePlans : List (Internal.PlannedBase (Values.Internal.declarations footer.fields)
    (narrow limits.typed footer.fields.length) input)
  baseOrder : basePlans.map (·.original.descriptor) = footer.dictionaries
  bases : Bases
  decoded : Internal.BasesDecoded limits basePlans bases
  bindings : {bindings : List (Stream.Mixed.Values.Internal.Binding bases) //
    bindings.map Stream.Mixed.Values.Internal.Binding.field = footer.fields}
  records : List (Internal.PlannedRecord (narrow limits.typed footer.fields.length) input)
  recordOrder : records.map (·.original.descriptor) = footer.records
  rowBudget : (records.map (·.original.block.message.metadata.rowCount)).sum ≤ limits.typed.file.totalRows

/-- Check original footer extents and budgets, reserve bounded LZ4 expansion,
then load the typed bases. Selected records use their own reserved body. -/
def readIndex (limits : Limits) (input : KBytes) : Except OpenError (Index limits input) := do
  let ⟨span, wireBound⟩ ← (File.Internal.openFooter limits.typed.file input).mapError (.file ∘ .file)
  match footerRead : readLz4MixedValueFileFooter limits.typed.file.ipc (input.slice span.start span.length) with
  | .error cause => throw (.file (.file (.footer cause)))
  | .ok footer =>
    let dictionaries := dictionaryFields footer.fields
    let layout ← (Many.Internal.checkLayoutFor (Internal.readSchema footer.compressedBody) limits.typed
      input span footer.fields dictionaries footer.dictionaries footer.records).mapError .file
    let (frames, work) ← (Many.Internal.checkFrameHeadersUsing readLz4BatchMessage limits.typed input
      footer.fields.length (rowWork footer.fields) dictionaries layout.work footer.dictionaries
      footer.records).mapError .file
    let budget : Internal.Budget := ⟨limits.physicalBytes, limits.body.expandedBytes, work⟩
    let (plans, remaining) ← Internal.reserveBases limits (Values.Internal.declarations footer.fields)
      0 budget frames.baseBlocks
    let records ← Internal.reserveRecords limits (Stream.Mixed.Values.Lz4.Internal.layoutFields footer.fields)
      0 remaining frames.recordBlocks
    let bases ← Internal.loadBases limits 0 plans.val
    let bindings ← (Stream.Mixed.Values.Internal.bindFields bases.val footer.fields).mapError fun
      | .stream (.missingBase id) => .file (.missingBase id)
      | _ => .file (.file (.schema (.malformed .batchLayout)))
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

def Internal.decodeRecord {limits : Limits} {input : KBytes} (index : Index limits input)
    (record : Internal.PlannedRecord (narrow limits.typed index.footer.fields.length) input) :
    Except Stream.Mixed.Values.Lz4.Error Batch := do
  let descriptor := record.original.descriptor
  let message := record.original.block.message
  let allowance ← record.allowance
  let logical ← Internal.expandBlock limits (narrow limits.typed index.footer.fields.length).ipc input
    (Stream.Mixed.Values.Lz4.Internal.layoutFields index.footer.fields) descriptor message allowance
  (Stream.Mixed.Values.Internal.readColumnsUsing Expanded.bytes 0 index.bindings.val message.metadata.nodes logical)
    |>.mapError .typed

def Index.readRecord {limits : Limits} {input : KBytes} (index : Index limits input)
    (record : Internal.PlannedRecord (narrow limits.typed index.footer.fields.length) input) : Except BatchError Batch :=
  (Internal.decodeRecord index record).mapError (BatchError.mk record.original.descriptor.offset)

def Index.readBatchAt {limits : Limits} {input : KBytes} (index : Index limits input) (ordinal : Nat) :
    Except BatchError (Option Batch) :=
  index.records[ordinal]?.mapM index.readRecord

def Index.observe {limits : Limits} {input : KBytes} (index : Index limits input) : Observation :=
  let (batches, failure) := File.Internal.observePrefix index.readRecord index.records
  ⟨batches, failure⟩

/-- Body interpretation at the physical extent of a checked footer block.
The same codec relation is used by the checked stream reader. -/
abbrev BodyWire (limits : Limits) (input : KBytes) (fields : List Arrow.Field)
    (descriptor : FileBlock) (message : BatchMessage) (allowance : Internal.Allowance)
    (logical : List Expanded) :=
  Stream.Mixed.Values.Lz4.BodyWire (Internal.streamLimits limits) input fields
    (allowance.state descriptor) 0 (descriptor.metadataLength - 8) message logical

structure BaseWire (limits : Limits) {frameLimits : File.Limits} {input : KBytes}
    {kinds : List (Int × Arrow.FieldType)} (base : Internal.PlannedBase kinds frameLimits input)
    (values : TypedColumn) : Prop where
  kind : values.kind = base.kind
  body : ∃ logical,
    BodyWire limits input [baseField base.kind] base.original.descriptor base.original.block.message
      base.allowance logical ∧
    Stream.Mixed.Values.Lz4.BaseColumnWire base.kind base.original.block.message.metadata.nodes logical values.cells

structure RecordWire {limits : Limits} {input : KBytes} (index : Index limits input)
    (record : Internal.PlannedRecord (narrow limits.typed index.footer.fields.length) input) (batch : Batch) : Prop where
  body : ∃ allowance logical,
    record.allowance = .ok allowance ∧
    BodyWire limits input (Stream.Mixed.Values.Lz4.Internal.layoutFields index.footer.fields)
      record.original.descriptor record.original.block.message allowance logical ∧
    Stream.Mixed.Values.ColumnsWireUsing index.bases Expanded.bytes index.footer.fields
      record.original.block.message.metadata.nodes logical batch

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4
