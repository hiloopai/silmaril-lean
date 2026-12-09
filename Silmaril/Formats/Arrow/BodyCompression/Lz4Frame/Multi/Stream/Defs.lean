module

public import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Defs
public import Silmaril.Formats.Arrow.BodyCompression.Stream.Defs
public import Silmaril.Formats.Arrow.MixedFlat.Events.Defs
import Silmaril.Formats.Arrow.BodyCompression.Thms

/-! Opt-in flat V5 BUFFER/LZ4_FRAME streams with completed-prefix Events. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Stream

open Silmaril.Relational

structure Limits where
  observation : ObservationLimits := { totalCells := 1024 * 1024 }
  body : Multi.Limits := {}
  wireBytes : Nat := 64 * 1024 * 1024
  physicalBytes : Nat := 64 * 1024 * 1024
  schemaNameBytes : Nat := 8 * 1024 * 1024
  deriving Repr

structure Budget where
  rows : Nat
  cells : Nat
  physical : Nat
  compressed : Nat
  expanded : Nat
  quota : Quota
  deriving DecidableEq, Repr

def Budget.initial (limits : Limits) : Budget :=
  ⟨limits.observation.totalRows, limits.observation.totalCells, limits.physicalBytes,
    limits.body.body.compressedBytes, limits.body.body.expandedBytes, limits.body.quota⟩

def Budget.bodyLimits (budget : Budget) (base : Multi.Limits) : Multi.Limits :=
  ⟨{ base.body with compressedBytes := budget.compressed, expandedBytes := budget.expanded }, budget.quota⟩

def Budget.observationLimits (budget : Budget) (base : ObservationLimits) : ObservationLimits :=
  { base with totalRows := budget.rows, totalCells := budget.cells }

def Budget.subtract (available used : Budget) : Budget :=
  ⟨available.rows - used.rows, available.cells - used.cells,
    available.physical - used.physical, available.compressed - used.compressed,
    available.expanded - used.expanded, available.quota.remaining used.quota⟩

def Budget.add (first rest : Budget) : Budget :=
  ⟨first.rows + rest.rows, first.cells + rest.cells, first.physical + rest.physical,
    first.compressed + rest.compressed, first.expanded + rest.expanded,
    ⟨first.quota.blocks + rest.quota.blocks, first.quota.work + rest.quota.work⟩⟩

def Budget.Within (used available : Budget) : Prop :=
  used.rows ≤ available.rows ∧ used.cells ≤ available.cells ∧ used.physical ≤ available.physical ∧
    used.compressed ≤ available.compressed ∧ used.expanded ≤ available.expanded ∧
    used.quota.blocks ≤ available.quota.blocks ∧ used.quota.work ≤ available.quota.work

inductive RecordError where
  | envelope (cause : Arrow.Error)
  | body (cause : Arrow.Error)
  | metadata (cause : BodyCompression.MetadataError)
  | metadataRepresentation
  | physicalLimit (required available : Nat)
  | buffer (cause : Multi.Error)
  | column (cause : BodyCompression.Error)
  | trailingBytes
  | batchLimit
  deriving DecidableEq, Repr

inductive Error where
  | openError (cause : BodyCompression.Stream.OpenError)
  | record (ordinal offset : Nat) (cause : RecordError)
  deriving DecidableEq, Repr

def mixedFields (fields : List Field) : List MixedFlat.Field :=
  fields.map fun field => ⟨field.name, field.nullable, .primitive field.type⟩

abbrev schema (fields : List Field) := MixedFlat.Events.schema (mixedFields fields)
abbrev EventStream := Arrow.Events.EventStream MixedFlat.Field (fun _ : Unit => MixedFlat.Events.Cell) Error

def observe (fields : List Field) (rows : Nat) (columns : List Column) : MixedFlat.Observed :=
  ⟨rows, (mixedFields fields).zip (columns.map MixedFlat.Column.primitive)⟩

structure Record (fields : List Field) where
  metadata : BodyCompression.Metadata
  buffers : List Expanded
  columns : List Column
  ordered : (observe fields metadata.batch.rowCount columns).columns.map Prod.fst = mixedFields fields
  aligned : ∀ pair ∈ (observe fields metadata.batch.rowCount columns).columns,
    (MixedFlat.Events.cells pair.2).length = metadata.batch.rowCount

def Record.event {fields : List Field} (record : Record fields) : MixedFlat.Events.Batch (schema fields) :=
  MixedFlat.Events.ofObserved (mixedFields fields)
    (observe fields record.metadata.batch.rowCount record.columns) record.ordered record.aligned

def Record.charge {fields : List Field} (record : Record fields) : Budget :=
  let rows := record.metadata.batch.rowCount
  ⟨rows, fields.length * rows, record.metadata.bodyLength,
    (record.buffers.map (·.plan.compressedLength)).sum, (record.buffers.map (·.plan.expandedLength)).sum,
    totalCharge record.buffers⟩

structure State where
  remaining : Nat
  ordinal : Nat
  offset : Nat
  budget : Budget

def State.advance {fields : List Field} (state : State) (size : Nat) (record : Record fields) : State :=
  ⟨state.remaining - 1, state.ordinal + 1, state.offset + 8 + size + record.metadata.bodyLength,
    state.budget.subtract record.charge⟩

def State.initial (limits : Limits) (start : Nat) : State :=
  ⟨limits.observation.ipc.batches, 0, start, Budget.initial limits⟩

namespace Internal

def openingLimits (limits : Limits) : BodyCompression.Stream.Limits :=
  { wireBytes := limits.wireBytes
    batch := { observation := limits.observation, schemaNameBytes := limits.schemaNameBytes } }

def admit (limits : Limits) (input : KBytes) :
    Except BodyCompression.Stream.OpenError (List Field × Nat) := do
  let opening := openingLimits limits
  BodyCompression.Stream.Internal.checkSource opening input
  let .metadata size ← (readEnvelope limits.observation.ipc input 0).mapError .envelope
    | throw (.envelope (.malformed .schemaOrder))
  let fields ← (BodyCompression.Internal.openSchema opening.batch (input.slice 8 size)).mapError .schema
  return (fields, 8 + size)

def decodeColumns (metadata : BodyCompression.Metadata) (fields : List Field) (buffers : List Expanded)
    {length : Nat} (layout : metadata.batch.Fits fields length) :
    Except RecordError (Record fields) := do
  match decoded : BodyCompression.Internal.readColumnsUsing Expanded.bytes 0 fields metadata.batch.nodes buffers with
  | .error cause => throw (.column cause)
  | .ok columns =>
    have shape : columns.length = fields.length ∧
        ∀ column ∈ columns, column.length = metadata.batch.rowCount := by
      exact (BodyCompression.Internal.readColumnsUsing_sound decoded).shape
        (fun pair member => (layout.2.2.1 pair member).1)
    return ⟨metadata, buffers, columns, by
      exact List.map_fst_zip (by simp [mixedFields, shape.1]),
      by
        intro pair member
        obtain ⟨field, value⟩ := pair
        obtain ⟨column, inColumns, rfl⟩ := List.mem_map.mp (List.of_mem_zip member).2
        simpa [MixedFlat.Events.cells] using shape.2 column inColumns⟩

def readRecord (limits : Limits) (input : KBytes) (fields : List Field) (state : State) (size : Nat) :
    Except RecordError (Record fields) := do
  let ipc := limits.observation.ipc
  let record := input.slice (state.offset + 8) size
  if !BodyCompression.Internal.compactSource 32 record then throw .metadataRepresentation
  let metadata ← (BodyCompression.readLz4Metadata ipc fields record).mapError .metadata
  if metadata.bodyLength > state.budget.physical then throw (.physicalLimit metadata.bodyLength state.budget.physical)
  let body ← (Arrow.readBody ipc input (state.offset + 8 + size) metadata.bodyLength).mapError .body
  if layout : metadata.batch.Fits fields body.len then
    (Body.checkBudget (state.budget.observationLimits limits.observation)
      fields.length metadata.batch.rowCount).mapError .body
    let buffers ← (Multi.readBody (state.budget.bodyLimits limits.body) metadata.bodyLength body
      metadata.batch.buffers).mapError .buffer
    decodeColumns metadata fields buffers layout
  else throw (.body (.malformed .batchLayout))

def readRecordLinked (limits : Limits) (input : KBytes) (fields : List Field)
    (state : State) (size : Nat) : Except RecordError (Record fields) := do
  let ipc := limits.observation.ipc
  let record := input.slice (state.offset + 8) size
  if !BodyCompression.Internal.compactSource 32 record then throw .metadataRepresentation
  let metadata ← (BodyCompression.readLz4Metadata ipc fields record).mapError .metadata
  if metadata.bodyLength > state.budget.physical then
    throw (.physicalLimit metadata.bodyLength state.budget.physical)
  let body ← (Arrow.readBody ipc input (state.offset + 8 + size) metadata.bodyLength).mapError .body
  if layout : metadata.batch.Fits fields body.len then
    (Body.checkBudget (state.budget.observationLimits limits.observation)
      fields.length metadata.batch.rowCount).mapError .body
    let buffers ← (Multi.readBodyLinked (state.budget.bodyLimits limits.body) metadata.bodyLength body
      metadata.batch.buffers).mapError .buffer
    decodeColumns metadata fields buffers layout
  else throw (.body (.malformed .batchLayout))

end Internal

/-- The next checked record and its successor state use the original byte cursor. -/
def readNext (limits : Limits) (input : KBytes) (fields : List Field) (state : State) :
    Except Error (Option (Record fields × State)) :=
  let reject := Error.record state.ordinal state.offset
  match readEnvelope limits.observation.ipc input state.offset with
  | .error cause => .error (reject (.envelope cause))
  | .ok .eos =>
    if state.offset + 8 = input.len then .ok none else .error (reject .trailingBytes)
  | .ok (.metadata size) =>
    if state.remaining = 0 then .error (reject .batchLimit)
    else
      ((Internal.readRecord limits input fields state size).mapError reject).map fun record =>
        some (record, state.advance size record)

def readNextLinked (limits : Limits) (input : KBytes) (fields : List Field)
    (state : State) : Except Error (Option (Record fields × State)) :=
  let reject := Error.record state.ordinal state.offset
  match readEnvelope limits.observation.ipc input state.offset with
  | .error cause => .error (reject (.envelope cause))
  | .ok .eos =>
    if state.offset + 8 = input.len then .ok none else .error (reject .trailingBytes)
  | .ok (.metadata size) =>
    if state.remaining = 0 then .error (reject .batchLimit)
    else
      ((Internal.readRecordLinked limits input fields state size).mapError reject).map fun record =>
        some (record, state.advance size record)

inductive Cursor : Scan.Schema MixedFlat.Field Unit → Type where
  | at (input : KBytes) (fields : List Field) (state : State) : Cursor (schema fields)

def reader (limits : Limits) :
    Arrow.Events.BatchReader KBytes MixedFlat.Field (fun _ => MixedFlat.Events.Cell) Error Cursor where
  openInput input :=
    ((Internal.admit limits input).mapError .openError).map fun (fields, start) =>
      ⟨schema fields, .at input fields (State.initial limits start)⟩
  next
    | .at input fields state =>
      (readNext limits input fields state).map (Option.map fun (record, next) =>
        (record.event, .at input fields next))
  close _ := .ok ()

def readAll (limits : Limits) (input : KBytes) : EventStream :=
  (reader limits).read (limits.observation.ipc.batches + 1) input

def readerLinked (limits : Limits) :
    Arrow.Events.BatchReader KBytes MixedFlat.Field (fun _ => MixedFlat.Events.Cell) Error Cursor where
  openInput input :=
    ((Internal.admit limits input).mapError .openError).map fun (fields, start) =>
      ⟨schema fields, .at input fields (State.initial limits start)⟩
  next
    | .at input fields state =>
      (readNextLinked limits input fields state).map (Option.map fun (record, next) =>
        (record.event, .at input fields next))
  close _ := .ok ()

def readAllLinked (limits : Limits) (input : KBytes) : EventStream :=
  (readerLinked limits).read (limits.observation.ipc.batches + 1) input

/-- One successful record retains the original envelope, metadata, physical
body and logical column assignment. -/
structure RecordWire (limits : Limits) (input : KBytes) (fields : List Field) (state : State)
    (size : Nat) (record : Record fields) : Prop where
  envelope : EnvelopeWire limits.observation.ipc input.toList state.offset (.metadata size)
  metadata : BodyCompression.readLz4Metadata limits.observation.ipc fields
    (input.slice (state.offset + 8) size) = .ok record.metadata
  metadataExact : (input.slice (state.offset + 8) size).toList =
    (input.toList.drop (state.offset + 8)).take size
  body : ∃ physical,
    Arrow.readBody limits.observation.ipc input (state.offset + 8 + size) record.metadata.bodyLength = .ok physical ∧
    physical.toList = (input.toList.drop (state.offset + 8 + size)).take record.metadata.bodyLength ∧
    record.metadata.batch.Fits fields physical.len ∧
    Multi.BodyWire (state.budget.bodyLimits limits.body) record.metadata.bodyLength physical
      record.metadata.batch.buffers record.buffers
  columns : BodyCompression.ColumnsWireUsing Expanded.bytes fields record.metadata.batch.nodes
    record.buffers record.columns
  within : record.charge.Within state.budget

inductive Prefix (limits : Limits) (input : KBytes) (fields : List Field) :
    State → List (Record fields) → State → Prop where
  | stop {state} : Prefix limits input fields state [] state
  | next {state record next rest final}
      (accepted : readNext limits input fields state = .ok (some (record, next)))
      (later : Prefix limits input fields next rest final) :
      Prefix limits input fields state (record :: rest) final

def totalRecords {fields : List Field} (records : List (Record fields)) : Budget :=
  records.foldr (fun record rest => record.charge.add rest) ⟨0, 0, 0, 0, 0, ⟨0, 0⟩⟩

def StopsAt (limits : Limits) (input : KBytes) (fields : List Field) (state : State) :
    Arrow.Events.Termination Error → Prop
  | .eos => readNext limits input fields state = .ok none
  | .readError cause => readNext limits input fields state = .error cause
  | _ => False

end Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Stream
