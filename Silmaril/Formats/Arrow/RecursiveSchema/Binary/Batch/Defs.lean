module

public import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Semantics.Defs
public import Silmaril.Formats.Arrow.Binary.Defs

/-! Checked recursive Binary, Boolean and signed RecordBatch frames. -/

namespace Silmaril.Formats.Arrow.RecursiveSchema.Binary.Batch

open RecursiveSchema.Batch (Carrier Cursor BufferWire LayoutKind FieldLayout PayloadResult)
open RecursiveSchema.Batch.Semantics (Presence)
namespace Layout

@[expose] public section

inductive Payload where
  | standard (buffer : Option Buffer)
  | binary (offsets data : Buffer)
  deriving BEq, Repr

def Payload.buffers : Payload → List Buffer
  | .standard buffer => buffer.toList
  | .binary offsets data => [offsets, data]

def standardKind : Kind → Option LogicalKind
  | .wire kind => some (.wire kind)
  | .boolean => some .boolean
  | .binary => none

/-- Normally a Binary array supplies an initial offset and one word per
slot. At length zero both payload descriptors may have zero length. -/
def OffsetExtent (node : FieldNode) (offsets data : Buffer) : Prop :=
  4 * (node.length + 1) ≤ offsets.length ∨
    (node.length = 0 ∧ offsets.length = 0 ∧ data.length = 0)

instance (node : FieldNode) (offsets data : Buffer) : Decidable (OffsetExtent node offsets data) := by
  unfold OffsetExtent
  infer_instance

inductive PayloadWire (carrier : Carrier) (cursor : Cursor) (node : FieldNode) :
    Kind → Payload → Nat → Cursor → Prop where
  | standard {kind logical buffer length next} :
      standardKind kind = some logical →
      RecursiveSchema.Batch.PayloadWireFor carrier cursor node logical buffer length next →
      PayloadWire carrier cursor node kind (.standard buffer) length next
  | binary {offsets data} :
      BufferWire carrier cursor offsets →
      BufferWire carrier (cursor.afterBuffer offsets) data →
      OffsetExtent node offsets data →
      PayloadWire carrier cursor node .binary (.binary offsets data) node.length
        ((cursor.afterBuffer offsets).afterBuffer data)

def readPayload (carrier : Carrier) (cursor : Cursor) (node : FieldNode) (kind : Kind) :
    Except RecursiveSchema.Batch.Error
      (PayloadResult Payload (PayloadWire carrier cursor node kind)) :=
  match kind with
  | .wire kind => readStandard (.wire kind) (.wire kind) rfl
  | .boolean => readStandard .boolean .boolean rfl
  | .binary => do
    let ⟨offsets, offsetsWire⟩ ← RecursiveSchema.Batch.readBuffer carrier cursor
    let afterOffsets := cursor.afterBuffer offsets
    let ⟨data, dataWire⟩ ← RecursiveSchema.Batch.readBuffer carrier afterOffsets
    if extent : OffsetExtent node offsets data then
      return ⟨.binary offsets data, node.length, afterOffsets.afterBuffer data,
        .binary offsetsWire dataWire extent⟩
    else throw (.payloadExtent cursor.bufferIndex (4 * (node.length + 1)) offsets.length)
where
  readStandard (kind : Kind) (logical : LogicalKind) (selected : standardKind kind = some logical) :
      Except RecursiveSchema.Batch.Error
        (PayloadResult Payload (PayloadWire carrier cursor node kind)) := do
    let result ← RecursiveSchema.Batch.readStandardPayload carrier cursor node logical
    return ⟨.standard result.payload, result.length, result.next, .standard selected result.wire⟩

end

end Layout

@[expose] public section

/-- Batch layout admission is supplied here. The Schema header still comes
from Binary's independent Schema-frame capability. -/
instance : LayoutKind Kind where
  Payload := Layout.Payload
  payloadBEq := inferInstance
  payloadRepr := inferInstance
  buffersPerField := 3
  arity
    | .wire kind => validArity kind
    | .boolean | .binary => (· == 0)
  arityError index kind count :=
    match kind with
    | .binary => .binaryArity index count
    | .boolean => .booleanArity index count
    | .wire kind => .arity index kind count
  wire := Layout.PayloadWire
  slots_unchanged proof := by
    cases proof with
    | standard _ wire => exact RecursiveSchema.Batch.standard_slots wire
    | binary => rfl
  read := Layout.readPayload

inductive Error where
  | layout (cause : RecursiveSchema.Batch.Error)
  | semantics (cause : RecursiveSchema.Batch.Semantics.Error)
  | binary (node : Nat) (cause : Arrow.Binary.Error)
  deriving DecidableEq, Repr

inductive Payload where
  | standard (payload : RecursiveSchema.Batch.Semantics.Payload)
  /-- One entry per physical slot. Consult the separate ancestor visibility
  and physical validity bitmaps to distinguish hidden slots from visible nulls. -/
  | binary (values : List (Option KBytes))

abbrev Limits := RecursiveSchema.Batch.Limits
abbrev Frame (limits : Limits) (schema : Schema) (input : KBytes) (offset : Nat) :=
  RecursiveSchema.Batch.Frame limits schema input offset
abbrev First (limits : Limits) (input : KBytes) := RecursiveSchema.Batch.First limits input Kind
abbrev Observation := RecursiveSchema.Batch.Semantics.Observation Payload

/-- Offset checking uses the flat Binary reader. The recursive traversal
checks and retains validity independently, so this binding needs only the
two payload buffers. -/
def binaryBuffers (body : KBytes) (offsets data : Buffer) : Arrow.Binary.Buffers :=
  ⟨.leaf 0 0, Body.sliceBuffer body offsets, Body.sliceBuffer body data⟩

def readSlot (buffers : Arrow.Binary.Buffers) (presence : Presence) (slot : Nat) :
    Except Arrow.Binary.Error (Option KBytes) := do
  let (lo, hi) ← Arrow.Binary.Offsets.readWindow .i32 buffers slot
  if presence.visible[slot]? = some true ∧ presence.valid[slot]? = some true then
    return some (buffers.data.slice lo (hi - lo))
  else return none

def readBinary (body : KBytes) (node : FieldNode) (offsets data : Buffer) (presence : Presence) :
    Except Arrow.Binary.Error (List (Option KBytes)) := do
  if node.length = 0 ∧ offsets.length = 0 ∧ data.length = 0 then return []
  let buffers := binaryBuffers body offsets data
  let _ ← Arrow.Binary.readOffset buffers 0
  (List.range node.length).mapM (readSlot buffers presence)

def decoder : RecursiveSchema.Batch.Semantics.Decoder Kind Layout.Payload Payload Error where
  fromCommon := .semantics
  readPayload body index node kind payload presence :=
    match Layout.standardKind kind, payload with
    | some logical, .standard buffer =>
      (RecursiveSchema.Batch.Semantics.readPayloadFor body index node.length logical buffer).map
        .standard |>.mapError .semantics
    | none, .binary offsets data =>
      (readBinary body node offsets data presence).map .binary |>.mapError (.binary index)
    | _, _ => .error (.semantics (.shape index))
  childVisibility presence
    | .standard payload => RecursiveSchema.Batch.Semantics.childVisibility presence payload
    | .binary _ => #[]

def decode {limits : Limits} {schema : Schema} {input : KBytes} {offset : Nat}
    (frame : Frame limits schema input offset) : Except Error Observation :=
  RecursiveSchema.Batch.Semantics.decodeWith decoder frame

/-- Validate the complete descriptor partition and slot budget before
materializing validity, visibility, primitive values and Binary slices. -/
def readFrame (limits : Limits) (schema : Schema) (input : KBytes) (offset : Nat) :
    Except Error (Frame limits schema input offset × Observation) := do
  let frame ← (RecursiveSchema.Batch.readFrame limits schema input offset).mapError .layout
  return (frame, ← decode frame)

/-- Read the original Schema followed by one checked RecordBatch. -/
def readFirst (limits : Limits) (input : KBytes) : Except Error (First limits input × Observation) := do
  let first ← (RecursiveSchema.Batch.readFirstFor Kind limits input).mapError .layout
  return (first, ← decode first.batch)

def SlotWire (buffers : Arrow.Binary.Buffers) (presence : Presence) (slot : Nat)
    (value : Option KBytes) : Prop :=
  ∃ lo hi, Arrow.Binary.OffsetWire buffers slot lo ∧
    Arrow.Binary.OffsetWire buffers (slot + 1) hi ∧ lo ≤ hi ∧
    value = if presence.visible[slot]? = some true ∧ presence.valid[slot]? = some true then
      some (buffers.data.slice lo (hi - lo)) else none

/-- Even hidden windows certify the original adjacent offset pair. A zero
row Binary array can instead have an omitted offset word and no windows. -/
def BinaryWire (body : KBytes) (node : FieldNode) (offsets data : Buffer) (presence : Presence)
    (values : List (Option KBytes)) : Prop :=
  let buffers := binaryBuffers body offsets data
  (node.length = 0 ∧ offsets.length = 0 ∧ data.length = 0 ∨
    ∃ initial, Arrow.Binary.OffsetWire buffers 0 initial) ∧
  List.Forall₂ (SlotWire buffers presence) (List.range node.length) values

inductive PayloadWire (body : KBytes) (node : FieldNode) (kind : Kind) (presence : Presence) :
    Layout.Payload → Payload → Prop where
  | standard {logical buffer payload} :
      Layout.standardKind kind = some logical →
      RecursiveSchema.Batch.Semantics.PayloadWireFor body node.length logical buffer payload →
      PayloadWire body node kind presence (.standard buffer) (.standard payload)
  | binary {offsets data values} :
      Layout.standardKind kind = none →
      BinaryWire body node offsets data presence values →
      PayloadWire body node kind presence (.binary offsets data) (.binary values)

structure ObservationWire {limits : Limits} {schema : Schema} {input : KBytes} {offset : Nat}
    (frame : Frame limits schema input offset) (observed : Observation) : Prop where
  frameWire : RecursiveSchema.Batch.FrameWire frame
  rowCount : observed.rowCount = frame.header.rowCount
  columns : RecursiveSchema.Batch.Semantics.ColumnsWireWith frame.body
    (fun node kind buffer presence payload => PayloadWire frame.body node kind presence buffer payload)
    decoder.childVisibility (Array.replicate frame.header.rowCount true)
    schema.fields frame.layout.fields.layouts observed.columns
  absolute : ∀ buffer ∈ frame.layout.fields.layouts.flatMap (FieldLayout.buffers Layout.Payload.buffers),
    (Body.sliceBuffer frame.body buffer).toList =
      (input.toList.drop (frame.bodyStart + buffer.offset)).take buffer.length

end

end Silmaril.Formats.Arrow.RecursiveSchema.Binary.Batch
