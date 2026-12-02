module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Defs

/-! Traversal of bounded flat typed dictionary streams with per-buffer
compression. The selected codec checks buffers and advances its allowance. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed

open Many.Internal (BasePass BaseStep Cursor baseFrameWork forWidth nextBaseWith nextRecordFrame
  readBasesWith recordFrameWork schemaWork)
open Signed.Internal (RecordStep readRecordsUsing)
open Values.Internal (Binding)

structure Profile (State Buffer Error Stop : Type) where
  schema : Arrow.Limits → KBytes → Except Arrow.Error (List MixedValueField)
  parse : Arrow.Limits → KBytes → Except Arrow.Error BatchMessage
  cursor : State → Cursor
  withCursor : State → Cursor → State
  bytes : Buffer → KBytes
  typedError : Values.Error → Error
  fail : State → Error → Stop
  finish : KBytes → State → Stop
  expand : Arrow.Limits → KBytes → List Arrow.Field → State → Nat → Nat → BatchMessage →
    Except Error (List Buffer × State)

structure Trace (Stop : Type) where
  fields : List MixedValueField
  bases : Bases
  batches : List Batch
  termination : Stop
  deriving DecidableEq, Repr

namespace Internal

variable {σ β ε τ : Type}

def layoutFields (fields : List MixedValueField) : List Arrow.Field :=
  fields.map (Signed.layoutField ∘ physical)

def bufferWork (size body buffers : Nat) : Nat := size + body + buffers

def workBeforeExpansion (structural size : Nat) (message : BatchMessage) : Nat :=
  structural + bufferWork size message.bodyLength message.metadata.buffers.length


def openBody (ipc : Arrow.Limits) (input : KBytes) (fields : List Arrow.Field)
    (start : Nat) (message : BatchMessage) : Except Arrow.Error KBytes := do
  let body ← readBody ipc input start message.bodyLength
  let _ ← validateBatch fields message.metadata body
  return body

/-- Charge physical and fixed work before inspecting the original body.
The adapter receives the same debit and exact physical slice. -/
def expandBodyUsing {result : Type} (typedError : Values.Error → ε)
    (physicalError : Nat → Nat → ε)
    (expand : Nat → KBytes → Except ε result)
    (ipc : Arrow.Limits) (input : KBytes) (fields : List Arrow.Field)
    (cursor : Cursor) (physical structural size : Nat) (message : BatchMessage) : Except ε result :=
  let work := workBeforeExpansion structural size message
  if physical < message.bodyLength then .error (physicalError message.bodyLength physical)
  else if cursor.work < work then .error (typedError (.stream .workLimit))
  else do
    let body ← (openBody ipc input fields (cursor.offset + 8 + size) message).mapError
      (typedError ∘ .stream ∘ .frame ∘ .body)
    expand work body

def decodeBase (bytes : β → KBytes) (typedError : Values.Error → ε)
    (kind : Arrow.FieldType) (nodes : List FieldNode) (buffers : List β) : Except ε TypedColumn :=
  ((Stream.Internal.readColumnUsing bytes kind nodes buffers).map (TypedColumn.mk kind)).mapError
    (typedError ∘ .stream ∘ .frame)

def openFrame (profile : Profile σ β ε τ) :=
  Stream.Internal.readNextUsing profile.parse

def readBase (profile : Profile σ β ε τ) (frameLimits : Stream.Limits) (input : KBytes)
    (state : σ) (entries : Nat) (kind : Arrow.FieldType) (size : Nat)
    (message : BatchMessage) (id : Int) (delta : Bool) : Except ε (BaseStep TypedColumn σ) := do
  let admitted ← (Many.Internal.readBaseBodyWith frameLimits (profile.cursor state) entries size message id delta
    (fun _ => .ok ())).mapError (profile.typedError ∘ .stream)
  let structural := baseFrameWork frameLimits.ipc.fields + message.metadata.rowCount
  let (logical, next) ← profile.expand frameLimits.ipc input [baseField kind] state structural size message
  let values ← decodeBase profile.bytes profile.typedError kind message.metadata.nodes logical
  return ⟨id, values, admitted.entries, next⟩

def selectBase (profile : Profile σ β ε τ) (frameLimits : Stream.Limits) (input : KBytes)
    (fields : List MixedValueField) (seen : Bases) (missing entries : Nat) (state : σ) :
    Except Many.Error (Except ε (BaseStep TypedColumn σ)) :=
  nextBaseWith frameLimits input (baseDeclarations fields) (·.1.id) seen missing (profile.cursor state)
    (fun (_, kind) size message id delta =>
      .ok (readBase profile frameLimits input state entries kind size message id delta))
    (openFrame profile frameLimits input)

def nextBase (profile : Profile σ β ε τ) (frameLimits : Stream.Limits) (input : KBytes) (fields : List MixedValueField)
    (seen : Bases) (missing entries : Nat) (state : σ) : Except ε (BaseStep TypedColumn σ) :=
  match selectBase profile frameLimits input fields seen missing entries state with
  | .error cause => .error (profile.typedError (.stream cause))
  | .ok result => result

def readRecord (profile : Profile σ β ε τ) (frameLimits : Stream.Limits) (input : KBytes) {bases : Bases}
    (bindings : List (Binding bases)) (perRow rows : Nat) (state : σ) (size : Nat) (message : BatchMessage) :
    Except ε (RecordStep Batch σ) :=
  let count := message.metadata.rowCount
  if rows < count then .error (profile.typedError (.stream (.frame .rowLimit)))
  else do
    let structural := recordFrameWork frameLimits.ipc.fields + perRow * count
    let (logical, next) ← profile.expand frameLimits.ipc input (layoutFields (bindings.map Binding.field))
      state structural size message
    let batch ← (Values.Internal.readColumnsUsing profile.bytes 0 bindings message.metadata.nodes
      logical).mapError profile.typedError
    return ⟨batch, rows - count, next⟩

def nextRecord (profile : Profile σ β ε τ) (frameLimits : Stream.Limits) (input : KBytes) {bases : Bases}
    (bindings : List (Binding bases)) (perRow fuel rows : Nat) (state : σ) :
    Except ε (Option (RecordStep Batch σ)) :=
  match nextRecordFrame frameLimits input bases fuel (profile.cursor state) (openFrame profile frameLimits input) with
  | .error cause => .error (profile.typedError (.stream cause))
  | .ok none => .ok none
  | .ok (some (size, message)) =>
    (readRecord profile frameLimits input bindings perRow rows state size message).map some

def afterBases (profile : Profile σ β ε τ) (limits : Values.Limits) (input : KBytes) (fields : List MixedValueField)
    (pass : BasePass TypedColumn σ ε) : List Batch × τ :=
  match pass.failure with
  | some cause => ([], profile.fail pass.cursor cause)
  | none =>
    match Values.Internal.prepare fields pass.seen.reverse (profile.cursor pass.cursor)
        (limits.stream.entries - pass.entries) with
    | .error cause => ([], profile.fail pass.cursor (profile.typedError cause))
    | .ok (bindings, cursor) =>
      readRecordsUsing profile.fail (profile.finish input) (profile.typedError (.stream (.frame .batchLimit)))
        (nextRecord profile (forWidth limits fields.length) input bindings.val (rowWork fields))
        limits.stream.ipc.batches limits.stream.totalRows (profile.withCursor pass.cursor cursor)


end Internal

open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Internal

/-- Full bases are loaded in arrival order. Each admitted record extends
the completed prefix at its original post-Schema ordinal and wire offset. -/
def read {σ β ε τ : Type} (profile : Profile σ β ε τ) (limits : Values.Limits)
    (initial : Cursor → σ) (input : KBytes) : Except Many.OpenError (Trace τ) := do
  let (fields, cursor) ← Mixed.Internal.openSchemaWith profile.schema dictionaryFields limits input
  let pass := readBasesWith (nextBase profile (forWidth limits fields.length) input fields)
    (dictionaryFields fields).length limits.stream.entries (initial cursor) []
  let (batches, stop) := afterBases profile limits input fields pass
  return ⟨fields, pass.seen.reverse, batches, stop⟩

/-- Codec-specific physical expansion and its exact budget transition. -/
structure WireSpec (σ β : Type) where
  body : KBytes → List Arrow.Field → σ → Nat → Nat → BatchMessage → List β → Prop
  next : KBytes → List Arrow.Field → σ → Nat → Nat → BatchMessage → List β → σ → Prop

variable {σ β ε τ : Type}

def ExpandSound (profile : Profile σ β ε τ) (spec : WireSpec σ β) : Prop :=
  ∀ {ipc input fields state structural size message logical next}, input.wf = true →
    profile.expand ipc input fields state structural size message = .ok (logical, next) →
    spec.body input fields state structural size message logical ∧
      spec.next input fields state structural size message logical next

abbrev MessageWire (profile : Profile σ β ε τ) := Stream.MessageWireUsing profile.parse

def BaseColumnWire (bytes : β → KBytes) (kind : Arrow.FieldType) (nodes : List FieldNode)
    (logical : List β) (cells : Column) : Prop :=
  ∃ node buffers, nodes = [node] ∧ Body.nextColumnUsing bytes kind logical = some (buffers, []) ∧
    Body.ColumnWire node buffers cells

structure BaseWire (profile : Profile σ β ε τ) (spec : WireSpec σ β) (frameLimits : Stream.Limits) (input : KBytes)
    (fields : List MixedValueField) (seen : Bases) (entries : Nat) (state : σ)
    (accepted : BaseStep TypedColumn σ) : Prop where
  declared : ∃ field, (field, accepted.values.kind) ∈ baseDeclarations fields ∧ field.id = accepted.id
  fresh : seen.lookup accepted.id = none
  frame : ∃ size message logical,
    MessageWire profile frameLimits input (profile.cursor state).offset size message ∧ message.kind = .dictionary accepted.id false ∧
    spec.body input [baseField accepted.values.kind] state
      (baseFrameWork frameLimits.ipc.fields + message.metadata.rowCount) size message logical ∧
    BaseColumnWire profile.bytes accepted.values.kind message.metadata.nodes logical accepted.values.cells ∧
    message.metadata.rowCount ≤ entries ∧ accepted.entries = entries - message.metadata.rowCount ∧
    spec.next input [baseField accepted.values.kind] state
      (baseFrameWork frameLimits.ipc.fields + message.metadata.rowCount) size message logical accepted.next

inductive BasesWire (profile : Profile σ β ε τ) (spec : WireSpec σ β) (frameLimits : Stream.Limits) (input : KBytes)
    (fields : List MixedValueField) : Nat → Nat → σ → Bases →
      BasePass TypedColumn σ ε → Prop where
  | complete {entries state seen} :
      BasesWire profile spec frameLimits input fields 0 entries state seen ⟨seen, state, entries, none⟩
  | failed {fuel entries state seen cause}
      (failure : Internal.nextBase profile frameLimits input fields seen (fuel + 1) entries state = .error cause) :
      BasesWire profile spec frameLimits input fields (fuel + 1) entries state seen ⟨seen, state, entries, some cause⟩
  | base {fuel entries state seen accepted pass}
      (original : BaseWire profile spec frameLimits input fields seen entries state accepted)
      (rest : BasesWire profile spec frameLimits input fields fuel accepted.entries accepted.next
        ((accepted.id, accepted.values) :: seen) pass) :
      BasesWire profile spec frameLimits input fields (fuel + 1) entries state seen pass

def RecordWire (profile : Profile σ β ε τ) (spec : WireSpec σ β) (frameLimits : Stream.Limits) (input : KBytes) (fields : List MixedValueField)
    (bases : Bases) (perRow rows : Nat) (state : σ)
    (accepted : RecordStep Batch σ) : Prop :=
  ∃ size message logical,
    MessageWire profile frameLimits input (profile.cursor state).offset size message ∧ message.kind = .record ∧
    spec.body input (Internal.layoutFields fields) state
      (recordFrameWork frameLimits.ipc.fields + perRow * message.metadata.rowCount) size message logical ∧
    ColumnsWireUsing bases profile.bytes fields message.metadata.nodes logical accepted.batch ∧
    message.metadata.rowCount ≤ rows ∧ accepted.rows = rows - message.metadata.rowCount ∧
    spec.next input (Internal.layoutFields fields) state
      (recordFrameWork frameLimits.ipc.fields + perRow * message.metadata.rowCount) size message logical accepted.next

/-- A successful frame extends the witnessed prefix by exactly one original
message. A refusal belongs to the next ordinal and physical byte offset. -/
inductive RecordsWire (profile : Profile σ β ε τ) (spec : WireSpec σ β) (frameLimits : Stream.Limits) (input : KBytes) {bases : Bases}
    (bindings : List (Binding bases)) (perRow : Nat) :
    Nat → Nat → σ → List Batch → τ → Prop where
  | failed {fuel rows state cause}
      (failure : Internal.nextRecord profile frameLimits input bindings perRow fuel rows state = .error cause) :
      RecordsWire profile spec frameLimits input bindings perRow fuel rows state [] (profile.fail state cause)
  | marker {fuel rows state} (wire : EnvelopeWire frameLimits.ipc input.toList (profile.cursor state).offset .eos) :
      RecordsWire profile spec frameLimits input bindings perRow fuel rows state [] (profile.finish input state)
  | record {fuel rows state accepted batches stop}
      (original : RecordWire profile spec frameLimits input (bindings.map Binding.field) bases perRow rows state accepted)
      (rest : RecordsWire profile spec frameLimits input bindings perRow fuel accepted.rows accepted.next batches stop) :
      RecordsWire profile spec frameLimits input bindings perRow (fuel + 1) rows state (accepted.batch :: batches) stop

def AfterBasesWire (profile : Profile σ β ε τ) (spec : WireSpec σ β) (limits : Values.Limits) (input : KBytes) (fields : List MixedValueField)
    (pass : BasePass TypedColumn σ ε) (batches : List Batch) (stop : τ) : Prop :=
  match pass.failure with
  | some cause => batches = [] ∧ stop = profile.fail pass.cursor cause
  | none =>
    match Values.Internal.prepare fields pass.seen.reverse (profile.cursor pass.cursor)
        (limits.stream.entries - pass.entries) with
    | .error cause => batches = [] ∧ stop = profile.fail pass.cursor (profile.typedError cause)
    | .ok (bindings, cursor) =>
      RecordsWire profile spec (forWidth limits fields.length) input bindings.val (rowWork fields)
        limits.stream.ipc.batches limits.stream.totalRows (profile.withCursor pass.cursor cursor) batches stop

structure TraceWire (profile : Profile σ β ε τ) (spec : WireSpec σ β) (limits : Values.Limits)
    (initial : Cursor → σ) (input : KBytes) (trace : Trace τ) : Prop where
  wireBound : input.len ≤ limits.stream.wireBytes
  source : input.wf = true
  distinct : ((dictionaryFields trace.fields).map (·.id)).Nodup
  schema : ∃ size pass,
    EnvelopeWire limits.stream.ipc input.toList 0 (.metadata size) ∧
    (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
    profile.schema limits.stream.ipc (input.slice 8 size) = .ok trace.fields ∧
    schemaWork trace.fields.length ≤ limits.work ∧
    BasesWire profile spec (forWidth limits trace.fields.length) input trace.fields
      (dictionaryFields trace.fields).length limits.stream.entries
      (initial ⟨0, 8 + size, limits.work - schemaWork trace.fields.length⟩) [] pass ∧
    trace.bases = pass.seen.reverse ∧
    AfterBasesWire profile spec limits input trace.fields pass trace.batches trace.termination

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed
