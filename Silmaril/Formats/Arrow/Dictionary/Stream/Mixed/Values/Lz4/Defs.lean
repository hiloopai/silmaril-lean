module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Defs
public import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Defs

/-! Bounded flat V5 streams with typed dictionaries and BUFFER/LZ4_FRAME
bodies. One full base per ID. Empty, literal and compressed descriptors
share a physical body, and column decoding consumes their logical bytes. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4

open BodyCompression.Lz4Frame (Expanded)
open Many.Internal (BasePass BaseStep Cursor baseFrameWork forWidth nextBaseWith nextRecordFrame
  readBasesWith recordFrameWork schemaWork)
open Signed.Internal (RecordStep readRecordsUsing)
open Values.Internal (Binding)

structure Limits where
  typed : Values.Limits := {}
  body : BodyCompression.Lz4Frame.Limits := {}
  physicalBytes : Nat := 64 * 1024 * 1024
  deriving Repr

inductive Error where
  | typed (cause : Values.Error)
  | physicalLimit (charged available : Nat)
  | buffer (cause : BodyCompression.Lz4Frame.Error)
  deriving DecidableEq, Repr

inductive Termination where
  | eos (offset : Nat)
  | failed (ordinal offset : Nat) (cause : Error)
  deriving DecidableEq, Repr

structure Trace where
  fields : List MixedValueField
  bases : Bases
  batches : List Batch
  termination : Termination
  deriving DecidableEq, Repr

namespace Internal

structure State where
  cursor : Cursor
  physical : Nat
  expanded : Nat

def initial (limits : Limits) (cursor : Cursor) : State :=
  ⟨cursor, limits.physicalBytes, limits.body.expandedBytes⟩

def fail (state : State) (cause : Error) : Termination :=
  .failed state.cursor.ordinal state.cursor.offset cause

def finish (input : KBytes) (state : State) : Termination :=
  if state.cursor.offset + 8 = input.len then .eos state.cursor.offset
  else fail state (.typed (.stream (.frame .trailingBytes)))

def openFrame :=
  Stream.Internal.readNextUsing readLz4BatchMessage

def layoutFields (fields : List MixedValueField) : List Arrow.Field :=
  fields.map (Signed.layoutField ∘ physical)

def bufferWork (size body buffers : Nat) : Nat := size + body + buffers

def workBeforeExpansion (structural size : Nat) (message : BatchMessage) : Nat :=
  structural + bufferWork size message.bodyLength message.metadata.buffers.length

def bodyLimits (limits : Limits) (state : State) (work : Nat) : BodyCompression.Lz4Frame.Limits :=
  { limits.body with expandedBytes := min state.expanded (state.cursor.work - work) }

def expandedBytes (buffers : List Expanded) : Nat := (buffers.map (·.bytes.len)).sum

def advance (state : State) (size body work expanded : Nat) : State :=
  ⟨state.cursor.advance size body (work + expanded), state.physical - body, state.expanded - expanded⟩

def bodyError (cause : Arrow.Error) : Error := .typed (.stream (.frame (.body cause)))

def openBody (ipc : Arrow.Limits) (input : KBytes) (fields : List Arrow.Field)
    (start : Nat) (message : BatchMessage) : Except Error KBytes := do
  let body ← (readBody ipc input start message.bodyLength).mapError bodyError
  let _ ← (validateBatch fields message.metadata body).mapError bodyError
  return body

def expandBody (limits : Limits) (ipc : Arrow.Limits) (input : KBytes) (fields : List Arrow.Field)
    (state : State) (structural size : Nat) (message : BatchMessage) : Except Error (List Expanded) :=
  let work := workBeforeExpansion structural size message
  if state.physical < message.bodyLength then .error (.physicalLimit message.bodyLength state.physical)
  else if state.cursor.work < work then .error (.typed (.stream .workLimit))
  else do
    let start := state.cursor.offset + 8 + size
    let body ← openBody ipc input fields start message
    (BodyCompression.Lz4Frame.readBody (bodyLimits limits state work) message.bodyLength body
      message.metadata.buffers).mapError .buffer

def decodeBase (kind : Arrow.FieldType) (nodes : List FieldNode) (buffers : List Expanded) :
    Except Error TypedColumn :=
  ((Stream.Internal.readColumnUsing Expanded.bytes kind nodes buffers).map (TypedColumn.mk kind)).mapError
    (.typed ∘ .stream ∘ .frame)

def readBase (limits : Limits) (frameLimits : Stream.Limits) (input : KBytes)
    (state : State) (entries : Nat) (kind : Arrow.FieldType) (size : Nat)
    (message : BatchMessage) (id : Int) (delta : Bool) : Except Error (BaseStep TypedColumn State) := do
  let admitted ← (Many.Internal.readBaseBodyWith frameLimits state.cursor entries size message id delta
    (fun _ => .ok ())).mapError (.typed ∘ .stream)
  let structural := baseFrameWork frameLimits.ipc.fields + message.metadata.rowCount
  let logical ← expandBody limits frameLimits.ipc input [baseField kind] state structural size message
  let values ← decodeBase kind message.metadata.nodes logical
  return ⟨id, values, admitted.entries, advance state size message.bodyLength
    (workBeforeExpansion structural size message) (expandedBytes logical)⟩

def selectBase (limits : Limits) (frameLimits : Stream.Limits) (input : KBytes)
    (fields : List MixedValueField) (seen : Bases) (missing entries : Nat) (state : State) :
    Except Many.Error (Except Error (BaseStep TypedColumn State)) :=
  nextBaseWith frameLimits input (baseDeclarations fields) (·.1.id) seen missing state.cursor
    (fun (_, kind) size message id delta =>
      .ok (readBase limits frameLimits input state entries kind size message id delta))
    (openFrame frameLimits input)

def nextBase (limits : Limits) (frameLimits : Stream.Limits) (input : KBytes) (fields : List MixedValueField)
    (seen : Bases) (missing entries : Nat) (state : State) : Except Error (BaseStep TypedColumn State) :=
  match selectBase limits frameLimits input fields seen missing entries state with
  | .error cause => .error (.typed (.stream cause))
  | .ok result => result

def readRecord (limits : Limits) (frameLimits : Stream.Limits) (input : KBytes) {bases : Bases}
    (bindings : List (Binding bases)) (perRow rows : Nat) (state : State) (size : Nat) (message : BatchMessage) :
    Except Error (RecordStep Batch State) :=
  let count := message.metadata.rowCount
  if rows < count then .error (.typed (.stream (.frame .rowLimit)))
  else do
    let structural := recordFrameWork frameLimits.ipc.fields + perRow * count
    let logical ← expandBody limits frameLimits.ipc input (layoutFields (bindings.map Binding.field))
      state structural size message
    let batch ← (Values.Internal.readColumnsUsing Expanded.bytes 0 bindings message.metadata.nodes
      logical).mapError .typed
    return ⟨batch, rows - count, advance state size message.bodyLength
      (workBeforeExpansion structural size message) (expandedBytes logical)⟩

def nextRecord (limits : Limits) (frameLimits : Stream.Limits) (input : KBytes) {bases : Bases}
    (bindings : List (Binding bases)) (perRow fuel rows : Nat) (state : State) :
    Except Error (Option (RecordStep Batch State)) :=
  match nextRecordFrame frameLimits input bases fuel state.cursor (openFrame frameLimits input) with
  | .error cause => .error (.typed (.stream cause))
  | .ok none => .ok none
  | .ok (some (size, message)) =>
    (readRecord limits frameLimits input bindings perRow rows state size message).map some

def afterBases (limits : Limits) (input : KBytes) (fields : List MixedValueField)
    (pass : BasePass TypedColumn State Error) : List Batch × Termination :=
  match pass.failure with
  | some cause => ([], fail pass.cursor cause)
  | none =>
    match Values.Internal.prepare fields pass.seen.reverse pass.cursor.cursor
        (limits.typed.stream.entries - pass.entries) with
    | .error cause => ([], fail pass.cursor (.typed cause))
    | .ok (bindings, cursor) =>
      readRecordsUsing fail (finish input) (.typed (.stream (.frame .batchLimit)))
        (nextRecord limits (forWidth limits.typed fields.length) input bindings.val (rowWork fields))
        limits.typed.stream.ipc.batches limits.typed.stream.totalRows { pass.cursor with cursor }

end Internal

/-- Open the mixed typed schema once. The reader retains only the complete
base and record prefix and the original offset and ordinal of any refusal. -/
def read (limits : Limits) (input : KBytes) : Except Many.OpenError Trace := do
  let (fields, cursor) ← Mixed.Internal.openSchemaWith readMixedValueLz4Fields dictionaryFields limits.typed input
  let pass := readBasesWith (Internal.nextBase limits (forWidth limits.typed fields.length) input fields)
    (dictionaryFields fields).length limits.typed.stream.entries (Internal.initial limits cursor) []
  let (batches, stop) := Internal.afterBases limits input fields pass
  return ⟨fields, pass.seen.reverse, batches, stop⟩

abbrev MessageWire := Stream.MessageWireUsing readLz4BatchMessage

/-- Physical descriptors still refer to the original carrier. The logical
byte buffers are separate and use the already-checked LZ4 body relation. -/
structure BodyWire (limits : Limits) (input : KBytes) (fields : List Arrow.Field)
    (state : Internal.State) (structural size : Nat) (message : BatchMessage)
    (logical : List Expanded) : Prop where
  original : ∃ body, body.len = message.bodyLength ∧
    body.toList = (input.toList.drop (state.cursor.offset + 8 + size)).take message.bodyLength ∧
    message.metadata.Fits fields body.len ∧
    BodyCompression.Lz4Frame.BodyWire
      (Internal.bodyLimits limits state (Internal.workBeforeExpansion structural size message))
      message.bodyLength body message.metadata.buffers logical
  physicalBound : message.bodyLength ≤ state.physical
  expandedBound : Internal.expandedBytes logical ≤ state.expanded
  workBound : Internal.workBeforeExpansion structural size message + Internal.expandedBytes logical ≤
    state.cursor.work

def BaseColumnWire (kind : Arrow.FieldType) (nodes : List FieldNode)
    (logical : List Expanded) (cells : Column) : Prop :=
  ∃ node buffers, nodes = [node] ∧ Body.nextColumnUsing Expanded.bytes kind logical = some (buffers, []) ∧
    Body.ColumnWire node buffers cells

structure BaseWire (limits : Limits) (frameLimits : Stream.Limits) (input : KBytes)
    (fields : List MixedValueField) (seen : Bases) (entries : Nat) (state : Internal.State)
    (accepted : BaseStep TypedColumn Internal.State) : Prop where
  declared : ∃ field, (field, accepted.values.kind) ∈ baseDeclarations fields ∧ field.id = accepted.id
  fresh : seen.lookup accepted.id = none
  frame : ∃ size message logical,
    MessageWire frameLimits input state.cursor.offset size message ∧ message.kind = .dictionary accepted.id false ∧
    BodyWire limits input [baseField accepted.values.kind] state
      (baseFrameWork frameLimits.ipc.fields + message.metadata.rowCount) size message logical ∧
    BaseColumnWire accepted.values.kind message.metadata.nodes logical accepted.values.cells ∧
    message.metadata.rowCount ≤ entries ∧ accepted.entries = entries - message.metadata.rowCount ∧
    accepted.next = Internal.advance state size message.bodyLength
      (Internal.workBeforeExpansion (baseFrameWork frameLimits.ipc.fields + message.metadata.rowCount) size message)
      (Internal.expandedBytes logical)

inductive BasesWire (limits : Limits) (frameLimits : Stream.Limits) (input : KBytes)
    (fields : List MixedValueField) : Nat → Nat → Internal.State → Bases →
      BasePass TypedColumn Internal.State Error → Prop where
  | complete {entries state seen} :
      BasesWire limits frameLimits input fields 0 entries state seen ⟨seen, state, entries, none⟩
  | failed {fuel entries state seen cause}
      (failure : Internal.nextBase limits frameLimits input fields seen (fuel + 1) entries state = .error cause) :
      BasesWire limits frameLimits input fields (fuel + 1) entries state seen ⟨seen, state, entries, some cause⟩
  | base {fuel entries state seen accepted pass}
      (original : BaseWire limits frameLimits input fields seen entries state accepted)
      (rest : BasesWire limits frameLimits input fields fuel accepted.entries accepted.next
        ((accepted.id, accepted.values) :: seen) pass) :
      BasesWire limits frameLimits input fields (fuel + 1) entries state seen pass

def RecordWire (limits : Limits) (frameLimits : Stream.Limits) (input : KBytes) (fields : List MixedValueField)
    (bases : Bases) (perRow rows : Nat) (state : Internal.State)
    (accepted : RecordStep Batch Internal.State) : Prop :=
  ∃ size message logical,
    MessageWire frameLimits input state.cursor.offset size message ∧ message.kind = .record ∧
    BodyWire limits input (Internal.layoutFields fields) state
      (recordFrameWork frameLimits.ipc.fields + perRow * message.metadata.rowCount) size message logical ∧
    ColumnsWireUsing bases Expanded.bytes fields message.metadata.nodes logical accepted.batch ∧
    message.metadata.rowCount ≤ rows ∧ accepted.rows = rows - message.metadata.rowCount ∧
    accepted.next = Internal.advance state size message.bodyLength
      (Internal.workBeforeExpansion
        (recordFrameWork frameLimits.ipc.fields + perRow * message.metadata.rowCount) size message)
      (Internal.expandedBytes logical)

/-- A successful frame extends the witnessed prefix by exactly one original
message. A refusal belongs to the next ordinal and physical byte offset. -/
inductive RecordsWire (limits : Limits) (frameLimits : Stream.Limits) (input : KBytes) {bases : Bases}
    (bindings : List (Binding bases)) (perRow : Nat) :
    Nat → Nat → Internal.State → List Batch → Termination → Prop where
  | failed {fuel rows state cause}
      (failure : Internal.nextRecord limits frameLimits input bindings perRow fuel rows state = .error cause) :
      RecordsWire limits frameLimits input bindings perRow fuel rows state [] (Internal.fail state cause)
  | marker {fuel rows state} (wire : EnvelopeWire frameLimits.ipc input.toList state.cursor.offset .eos) :
      RecordsWire limits frameLimits input bindings perRow fuel rows state [] (Internal.finish input state)
  | record {fuel rows state accepted batches stop}
      (original : RecordWire limits frameLimits input (bindings.map Binding.field) bases perRow rows state accepted)
      (rest : RecordsWire limits frameLimits input bindings perRow fuel accepted.rows accepted.next batches stop) :
      RecordsWire limits frameLimits input bindings perRow (fuel + 1) rows state (accepted.batch :: batches) stop

def AfterBasesWire (limits : Limits) (input : KBytes) (fields : List MixedValueField)
    (pass : BasePass TypedColumn Internal.State Error) (batches : List Batch) (stop : Termination) : Prop :=
  match pass.failure with
  | some cause => batches = [] ∧ stop = Internal.fail pass.cursor cause
  | none =>
    match Values.Internal.prepare fields pass.seen.reverse pass.cursor.cursor
        (limits.typed.stream.entries - pass.entries) with
    | .error cause => batches = [] ∧ stop = Internal.fail pass.cursor (.typed cause)
    | .ok (bindings, cursor) =>
      RecordsWire limits (forWidth limits.typed fields.length) input bindings.val (rowWork fields)
        limits.typed.stream.ipc.batches limits.typed.stream.totalRows { pass.cursor with cursor } batches stop

structure TraceWire (limits : Limits) (input : KBytes) (trace : Trace) : Prop where
  wireBound : input.len ≤ limits.typed.stream.wireBytes
  source : input.wf = true
  distinct : ((dictionaryFields trace.fields).map (·.id)).Nodup
  schema : ∃ size pass,
    EnvelopeWire limits.typed.stream.ipc input.toList 0 (.metadata size) ∧
    (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
    readMixedValueLz4Fields limits.typed.stream.ipc (input.slice 8 size) = .ok trace.fields ∧
    schemaWork trace.fields.length ≤ limits.typed.work ∧
    BasesWire limits (forWidth limits.typed trace.fields.length) input trace.fields
      (dictionaryFields trace.fields).length limits.typed.stream.entries
      (Internal.initial limits ⟨0, 8 + size, limits.typed.work - schemaWork trace.fields.length⟩) [] pass ∧
    trace.bases = pass.seen.reverse ∧
    AfterBasesWire limits input trace.fields pass trace.batches trace.termination

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4
