module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Defs

/-! Indexed V5 typed dictionary files using the same BUFFER/LZ4_FRAME body
profile as the typed stream. Physical extents are checked in physical order.
Dictionary loading and record selection follow the two footer vectors. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Linked

open Stream.Mixed.Values (Bases Batch TypedColumn baseField dictionaryFields rowWork)
open BodyCompression.Lz4Frame (Plan)
open BodyCompression.Lz4Frame.Multi (Expanded Quota)
open Many (narrow)

structure Limits where
  typed : Values.Limits := {}
  body : BodyCompression.Lz4Frame.Multi.Limits := {}
  physicalBytes : Nat := 64 * 1024 * 1024
  deriving Repr

inductive BudgetKind where
  | physicalBytes | expandedBytes | work
  deriving DecidableEq, Repr

inductive OpenError where
  | file (cause : Values.OpenError)
  | budget (role : Many.BlockRole) (offset : Nat) (kind : BudgetKind) (charged available : Nat)
  | body (role : Many.BlockRole) (offset : Nat) (cause : Stream.Mixed.Values.Lz4.Linked.Error)
  deriving DecidableEq, Repr

abbrev BatchError := Compressed.BatchError Stream.Mixed.Values.Lz4.Linked.Error
abbrev BatchError.mk := @Compressed.BatchError.mk Stream.Mixed.Values.Lz4.Linked.Error
abbrev BatchError.offset (result : BatchError) := Compressed.BatchError.offset result
abbrev BatchError.cause (result : BatchError) := Compressed.BatchError.cause result

abbrev Observation := Compressed.Observation Stream.Mixed.Values.Lz4.Linked.Error
abbrev Observation.mk := @Compressed.Observation.mk Stream.Mixed.Values.Lz4.Linked.Error
abbrev Observation.batches (result : Observation) := Compressed.Observation.batches result
abbrev Observation.failure (result : Observation) := Compressed.Observation.failure result

abbrev BaseBlock (limits : File.Limits) (input : KBytes) :=
  Many.BaseBlock limits input readLz4BatchMessage

abbrev RecordBlock (limits : File.Limits) (input : KBytes) :=
  File.RecordBlock limits input readLz4BatchMessage

namespace Internal

open Stream.Mixed.Values.Lz4.Linked.Internal (State openBody expandBody)

abbrev readSchema := Compressed.Internal.readSchema readMixedValueLz4Schema

structure Budget where
  physical : Nat
  expanded : Nat
  work : Nat
  quota : Quota

def Budget.debit (budget : Budget) (physical expanded work : Nat) (quota : Quota) : Budget :=
  ⟨budget.physical - physical, budget.expanded - expanded, budget.work - work,
    budget.quota.remaining quota⟩

structure Allowance where
  expanded : Nat
  work : Nat
  quota : Quota

def Allowance.state (allowance : Allowance) (descriptor : FileBlock) : State :=
  ⟨⟨0, descriptor.offset, allowance.work⟩, descriptor.bodyLength, allowance.expanded,
    allowance.quota⟩

def streamLimits (limits : Limits) : Stream.Mixed.Values.Lz4.Linked.Limits :=
  { body := limits.body }

/-- Reserve both prefix scans and the declared expansion before loading any
base or decoding any record. A malformed record plan spends its physical and
structural allowance and is kept as a selected-read error. -/
def reserve (limits : Limits) (ipc : Arrow.Limits) (input : KBytes) (fields : List Arrow.Field)
    (role : Many.BlockRole) (descriptor : FileBlock) (message : BatchMessage) (budget : Budget) :
    Except OpenError (Except Stream.Mixed.Values.Lz4.Linked.Error Allowance × Budget) := do
  let refuse := OpenError.budget role descriptor.offset
  let work ← Compressed.Internal.reserveFixed (refuse .physicalBytes) (refuse .work)
    descriptor message budget.physical budget.work
  let fixed := 2 * work
  let allowance : Allowance := ⟨budget.expanded, budget.work - fixed, budget.quota⟩
  match expandBody (streamLimits limits) ipc input fields (allowance.state descriptor) 0
      (descriptor.metadataLength - 8) message with
  | .error (.physicalLimit charged available) =>
    throw (refuse .physicalBytes charged available)
  | .error (.buffer (.workLimit _ charged available)) =>
    throw (refuse .work (fixed + charged) (fixed + available))
  | .error cause =>
    return (.error cause, budget.debit descriptor.bodyLength 0 fixed ⟨0, 0⟩)
  | .ok buffers =>
    let expanded := (buffers.map (·.bytes.len)).sum
    let quota := BodyCompression.Lz4Frame.Multi.totalCharge buffers
    return (.ok ⟨expanded, budget.work - fixed, quota⟩,
      budget.debit descriptor.bodyLength expanded (fixed + expanded) quota)

def expandBlock (limits : Limits) (ipc : Arrow.Limits) (input : KBytes) (fields : List Arrow.Field)
    (descriptor : FileBlock) (message : BatchMessage) (allowance : Allowance) :
    Except Stream.Mixed.Values.Lz4.Linked.Error (List Expanded) :=
  expandBody (streamLimits limits) ipc input fields (allowance.state descriptor) 0
    (descriptor.metadataLength - 8) message

def profile (limits : Limits) : Compressed.Profile Allowance Expanded Stream.Mixed.Values.Lz4.Linked.Error where
  schema := readMixedValueLz4Schema
  footer := readLz4MixedValueFileFooter
  parse := readLz4BatchMessage
  expand := expandBlock limits
  bytes := Expanded.bytes
  typedError := .typed

def reservation (limits : Limits) : Compressed.Reservation Allowance Stream.Mixed.Values.Lz4.Linked.Error Budget OpenError where
  initial := fun work => ⟨limits.physicalBytes, limits.body.body.expandedBytes, work, limits.body.quota⟩
  fileError := .file
  bodyError := .body
  reserve := reserve limits

abbrev PlannedBase := Compressed.Internal.PlannedBase readLz4BatchMessage Allowance
abbrev PlannedRecord :=
  Compressed.Internal.PlannedRecord readLz4BatchMessage Allowance Stream.Mixed.Values.Lz4.Linked.Error

abbrev reserveBases {frameLimits : File.Limits} {input : KBytes} (limits : Limits) :=
  @Compressed.Internal.reserveBases Allowance Stream.Mixed.Values.Lz4.Linked.Error Budget OpenError
    readLz4BatchMessage frameLimits input (reservation limits)
abbrev reserveRecords {frameLimits : File.Limits} {input : KBytes} (limits : Limits) :=
  @Compressed.Internal.reserveRecords Allowance Stream.Mixed.Values.Lz4.Linked.Error Budget OpenError
    readLz4BatchMessage frameLimits input (reservation limits)

abbrev readBase {frameLimits : File.Limits} {input : KBytes}
    {kinds : List (Int × Arrow.FieldType)} (limits : Limits) :=
  Compressed.Internal.readBase (frameLimits := frameLimits) (input := input)
    (kinds := kinds) (profile limits)
abbrev BasesDecoded (limits : Limits) := @Compressed.Internal.BasesDecoded _ _ _ (profile limits)
abbrev loadBases {frameLimits : File.Limits} {input : KBytes}
    {kinds : List (Int × Arrow.FieldType)} (limits : Limits) :=
  Compressed.Internal.loadBases (frameLimits := frameLimits) (input := input)
    (kinds := kinds) (profile limits) OpenError.body

end Internal

abbrev Index (limits : Limits) := Compressed.Index (Internal.profile limits) limits.typed

/-- Check original footer extents and budgets, reserve bounded LZ4 expansion,
then load the typed bases. Selected records use their own reserved body. -/
def readIndex (limits : Limits) (input : KBytes) : Except OpenError (Index limits input) :=
  Compressed.readIndex (Internal.profile limits) (Internal.reservation limits) limits.typed input

def Internal.decodeRecord {limits : Limits} {input : KBytes} (index : Index limits input)
    (record : Internal.PlannedRecord (narrow limits.typed index.footer.fields.length) input) :
    Except Stream.Mixed.Values.Lz4.Linked.Error Batch :=
  Compressed.Internal.decodeRecord index record

def Index.readRecord {limits : Limits} {input : KBytes} (index : Index limits input)
    (record : Internal.PlannedRecord (narrow limits.typed index.footer.fields.length) input) : Except BatchError Batch :=
  Compressed.Index.readRecord index record

def Index.readBatchAt {limits : Limits} {input : KBytes} (index : Index limits input) (ordinal : Nat) :
    Except BatchError (Option Batch) :=
  Compressed.Index.readBatchAt index ordinal

def Index.observe {limits : Limits} {input : KBytes} (index : Index limits input) : Observation :=
  Compressed.Index.observe index

/-- Body interpretation at the physical extent of a checked footer block.
The same codec relation is used by the checked stream reader. -/
abbrev BodyWire (limits : Limits) (input : KBytes) (fields : List Arrow.Field)
    (descriptor : FileBlock) (message : BatchMessage) (allowance : Internal.Allowance)
    (logical : List Expanded) :=
  ∃ body, body.len = message.bodyLength ∧ body.wf = true ∧
    body.toList = (input.toList.drop
      (descriptor.offset + 8 + (descriptor.metadataLength - 8))).take message.bodyLength ∧
    message.metadata.Fits fields body.len ∧
    BodyCompression.Lz4Frame.Multi.readBodyLinked
      (Stream.Mixed.Values.Lz4.Linked.Internal.bodyLimits (Internal.streamLimits limits)
        (allowance.state descriptor)
        (Stream.Mixed.Values.Lz4.Linked.Internal.workBeforeExpansion 0
          (descriptor.metadataLength - 8) message))
      message.bodyLength body message.metadata.buffers = .ok logical

abbrev BaseWire (limits : Limits) {frameLimits : File.Limits} {input : KBytes}
    {kinds : List (Int × Arrow.FieldType)} :=
  Compressed.BaseWire (Internal.profile limits) (BodyWire limits)
    (frameLimits := frameLimits) (input := input) (kinds := kinds)

abbrev RecordWire {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.RecordWire (BodyWire limits) index

abbrev Internal.PlannedBase.mk := @Compressed.Internal.PlannedBase.mk readLz4BatchMessage Allowance

abbrev Internal.PlannedRecord.mk := @Compressed.Internal.PlannedRecord.mk readLz4BatchMessage Allowance Stream.Mixed.Values.Lz4.Linked.Error

abbrev Internal.BasesDecoded.nil (limits : Limits) := @Compressed.Internal.BasesDecoded.nil _ _ _ (Internal.profile limits)
abbrev Internal.BasesDecoded.cons (limits : Limits) := @Compressed.Internal.BasesDecoded.cons _ _ _ (Internal.profile limits)


-- Keep qualified constructor and projection names for the LZ4 interface.
abbrev Index.mk (limits : Limits) (input : KBytes) :=
  @Compressed.Index.mk _ _ _ (Internal.profile limits) limits.typed input

abbrev BaseWire.mk (limits : Limits) {frameLimits : File.Limits} {input : KBytes}
    {kinds : List (Int × Arrow.FieldType)} :=
  @Compressed.BaseWire.mk _ _ _ (Internal.profile limits) (BodyWire limits) frameLimits input kinds

abbrev BaseWire.kind {limits : Limits} {frameLimits : File.Limits} {input : KBytes}
    {kinds : List (Int × Arrow.FieldType)} {base : Internal.PlannedBase kinds frameLimits input}
    {values : TypedColumn} (wire : BaseWire limits base values) :=
  Compressed.BaseWire.kind wire

abbrev BaseWire.body {limits : Limits} {frameLimits : File.Limits} {input : KBytes}
    {kinds : List (Int × Arrow.FieldType)} {base : Internal.PlannedBase kinds frameLimits input}
    {values : TypedColumn} (wire : BaseWire limits base values) :=
  Compressed.BaseWire.body wire

abbrev RecordWire.mk {limits : Limits} {input : KBytes} (index : Index limits input) :=
  @Compressed.RecordWire.mk _ _ _ (Internal.profile limits) limits.typed input (BodyWire limits) index

abbrev RecordWire.body {limits : Limits} {input : KBytes} {index : Index limits input}
    {record : Internal.PlannedRecord (narrow limits.typed index.footer.fields.length) input}
    {batch : Batch} (wire : RecordWire index record batch) :=
  Compressed.RecordWire.body wire

abbrev Index.wireBound {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.Index.wireBound index

abbrev Index.span {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.Index.span index

abbrev Index.footer {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.Index.footer index

abbrev Index.footerRead {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.Index.footerRead index

abbrev Index.layout {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.Index.layout index

abbrev Index.basePlans {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.Index.basePlans index

abbrev Index.baseOrder {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.Index.baseOrder index

abbrev Index.bases {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.Index.bases index

abbrev Index.decoded {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.Index.decoded index

abbrev Index.bindings {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.Index.bindings index

abbrev Index.records {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.Index.records index

abbrev Index.recordOrder {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.Index.recordOrder index

abbrev Index.rowBudget {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.Index.rowBudget index

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Linked
