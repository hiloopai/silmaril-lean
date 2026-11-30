module

public import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Defs
public import Silmaril.Formats.Parquet.Plain.Defs
public import Mathlib.Data.List.Forall2

/-! The physical columns of one checked recursive RecordBatch.
Every node retains its own validity and its visibility through ancestors. -/

namespace Silmaril.Formats.Arrow.RecursiveSchema.Batch.Semantics

@[expose] public section

inductive Error where
  | layout (cause : Batch.Error)
  | shape (node : Nat)
  | bitmap (node slot : Nat)
  | nullCount (node declared actual : Nat)
  | requiredNull (node slot : Nat)
  | boolean (node : Nat) (cause : Parquet.Plain.Error)
  | words (node : Nat) (cause : Parquet.Plain.Error)
  | offset (node slot : Nat)
  deriving DecidableEq, Repr

structure Presence where
  /-- Whether all ancestors expose this physical slot. -/
  visible : Array Bool
  /-- This node's own stored validity, independent of ancestor visibility. -/
  valid : Array Bool
  deriving BEq, Repr

def Presence.present (presence : Presence) : Array Bool :=
  presence.visible.zipWith (· && ·) presence.valid

inductive Payload where
  | boolean (bits : List Bool)
  | int32 (words : List Int32)
  | int64 (words : List Int64)
  | struct
  | list (offsets : Array Nat)
  deriving BEq, Repr

inductive Column (P : Type := Payload) where
  | node (presence : Presence) (payload : P) (children : List (Column P))
  deriving BEq, Repr

structure Observation (P : Type := Payload) where
  rowCount : Nat
  columns : List (Column P)
  deriving BEq, Repr

def requiredNull (nullable : Bool) (presence : Presence) : Option Nat :=
  if nullable then none else
    (List.range presence.valid.size).find? fun i =>
      presence.visible[i]?.getD false && !presence.valid[i]?.getD false

def readPresence (body : KBytes) (index : Nat) (node : FieldNode) (buffer : Buffer)
    (nullable : Bool) (visible : Array Bool) : Except Error Presence := do
  if visible.size ≠ node.length then throw (.shape index)
  let bitmap := Body.sliceBuffer body buffer
  let bits ← (List.range node.length).mapM fun slot =>
    match Body.validAt bitmap slot with
    | some bit => .ok bit
    | none => .error (.bitmap index slot)
  let count := bits.countP (!·)
  if count ≠ node.nullCount then .error (.nullCount index node.nullCount count)
  else
    let presence : Presence := ⟨visible, bits.toArray⟩
    match requiredNull nullable presence with
    | some slot => .error (.requiredNull index slot)
    | none => .ok presence

def readPayloadFor (body : KBytes) (index length : Nat) (kind : LogicalKind)
    (buffer : Option Buffer) : Except Error Payload :=
  match kind, buffer with
  | .boolean, some buffer =>
    (Parquet.Plain.decodeBoolean length ⟨(Body.sliceBuffer body buffer).toByteArray⟩).map
      .boolean |>.mapError (.boolean index)
  | .wire .struct, none => .ok .struct
  | .wire .int32, some buffer =>
    (Parquet.Plain.decodeInt32 length ⟨(Body.sliceBuffer body buffer).toByteArray⟩).map
      .int32 |>.mapError (.words index)
  | .wire .int64, some buffer =>
    (Parquet.Plain.decodeInt64 length ⟨(Body.sliceBuffer body buffer).toByteArray⟩).map
      .int64 |>.mapError (.words index)
  | .wire .list, some buffer => do
    let bytes := Body.sliceBuffer body buffer
    let offsets ← (List.range (length + 1)).mapM fun slot =>
      match Body.offsetAt bytes slot with
      | some value => .ok value
      | none => .error (.offset index slot)
    return .list offsets.toArray
  | _, _ => .error (.shape index)

def readPayload (body : KBytes) (index length : Nat) (kind : Wire.Kind)
    (buffer : Option Buffer) : Except Error Payload :=
  readPayloadFor body index length (.wire kind) buffer

/-- Copy the parent visibility bit to each member of the corresponding
List window. Checked offsets start at zero and delimit consecutive disjoint
windows, so the total expansion is exactly the physical child length. -/
def listVisibility (present : Array Bool) (offsets : Array Nat) : Array Bool :=
  ((List.range present.size).flatMap fun i =>
    List.replicate (offsets[i + 1]?.getD 0 - offsets[i]?.getD 0) (present[i]?.getD false)).toArray

def childVisibility (presence : Presence) (payload : Payload) : Array Bool :=
  match payload with
  | .list offsets => listVisibility presence.present offsets
  | .struct => presence.present
  | .boolean _ | .int32 _ | .int64 _ => #[]

def decodeColumnsWith {K L P ε : Type} (shape : Nat → ε)
    (readColumn : Nat → Field K → FieldLayout L → Except ε (Column P × Nat)) :
    Nat → List (Field K) → List (FieldLayout L) → Except ε (List (Column P) × Nat)
  | index, [], [] => .ok ([], index)
  | index, field :: fields, layout :: layouts => do
    let (column, next) ← readColumn index field layout
    let (columns, next) ← decodeColumnsWith shape readColumn next fields layouts
    return (column :: columns, next)
  | index, _, _ => .error (shape index)

/-- Share validity, ancestor visibility traversal, and positional decoding.
Only the node's own payload reader and its visibility rule vary by layout. -/
structure Decoder (K L P ε : Type) where
  fromCommon : Error → ε
  readPayload : KBytes → Nat → FieldNode → K → L → Presence → Except ε P
  childVisibility : Presence → P → Array Bool

def decodeColumnWith {K L P ε : Type} (decoder : Decoder K L P ε) (body : KBytes) :
    Nat → Array Bool → Nat → Field K → FieldLayout L → Except ε (Column P × Nat)
  | 0, _, index, _, _ => .error (decoder.fromCommon (.shape index))
  | depth + 1, visible, index, .node _ nullable kind fields, .field node bitmap buffer layouts => do
    let presence ← (readPresence body index node bitmap nullable visible).mapError decoder.fromCommon
    let payload ← decoder.readPayload body index node kind buffer presence
    let (children, next) ← decodeColumnsWith (fun i => decoder.fromCommon (.shape i))
      (decodeColumnWith decoder body depth (decoder.childVisibility presence payload))
      (index + 1) fields layouts
    return (.node presence payload children, next)

def standardDecoder (K : Type) [IpcKind K] : Decoder K (Option Buffer) Payload Error where
  fromCommon := id
  readPayload body index node kind buffer _ :=
    readPayloadFor body index node.length (IpcKind.logical kind) buffer
  childVisibility := childVisibility

def decodeColumns {K : Type}
    (readColumn : Nat → Field K → FieldLayout → Except Error (Column × Nat)) :
    Nat → List (Field K) → List FieldLayout → Except Error (List Column × Nat) :=
  decodeColumnsWith Error.shape readColumn

def decodeColumn {K : Type} [IpcKind K] (body : KBytes) :
    Nat → Array Bool → Nat → Field K → FieldLayout → Except Error (Column × Nat) :=
  decodeColumnWith (standardDecoder K) body

/-- Decode the physical observation of one original checked frame.
The zero-width case retains the original row count. -/
def decodeWith {K P ε : Type} [LayoutKind K]
    (decoder : Decoder K (LayoutKind.Payload (K := K)) P ε)
    {limits : Batch.Limits} {schema : Schema K} {input : KBytes} {offset : Nat}
    (frame : Frame limits schema input offset) : Except ε (Observation P) := do
  let rows := frame.header.rowCount
  let visible := Array.replicate rows true
  let (columns, _) ← decodeColumnsWith (fun i => decoder.fromCommon (.shape i))
    (decodeColumnWith decoder frame.body limits.schema.depth visible)
    0 schema.fields frame.layout.fields.layouts
  return ⟨rows, columns⟩

def decode {K : Type} [IpcKind K] {limits : Batch.Limits} {schema : Schema K}
    {input : KBytes} {offset : Nat} (frame : Frame limits schema input offset) : Except Error Observation :=
  decodeWith (standardDecoder K) frame

/-- On a native IPC carrier, the checked layout runs before semantic decoding. -/
def readFirstFor (K : Type) [IpcKind K] (limits : Batch.Limits) (input : KBytes) :
    Except Error (First limits input K × Observation) := do
  let first ← (Batch.readFirstFor K limits input).mapError .layout
  return (first, ← decode first.batch)

def readFirst (limits : Batch.Limits) (input : KBytes) :
    Except Error (First limits input × Observation) :=
  readFirstFor Wire.Kind limits input

structure PresenceWire (body : KBytes) (node : FieldNode) (buffer : Buffer) (nullable : Bool)
    (visible : Array Bool) (presence : Presence) : Prop where
  fromAncestors : presence.visible = visible
  visibilityLength : visible.size = node.length
  fromBitmap : List.Forall₂ (fun slot valid =>
    Body.validAt (Body.sliceBuffer body buffer) slot = some valid)
    (List.range node.length) presence.valid.toList
  nullCount : presence.valid.toList.countP (!·) = node.nullCount
  required : requiredNull nullable presence = none

/-- Signed words partition the complete original fixed-width region. -/
def SignedWords {α : Type} (width count : Nat) (value : List UInt8 → α)
    (bytes : KBytes) (observed : List α) : Prop :=
  ∃ words : List (List UInt8), bytes.toList = words.flatten ∧ words.length = count ∧
    (∀ word ∈ words, word.length = width) ∧ observed = words.map value

/-- Every original slot consumes one LSB-first bit, including physical
slots hidden by validity or ancestors. Trailing high bits are unobserved. -/
def PackedBooleans (length : Nat) (bytes : KBytes) (bits : List Bool) : Prop :=
  bytes.toList.length = (length + 7) / 8 ∧ bits.length = length ∧
    ∀ index, (bound : index < bits.length) →
      (bytes.toList[index / 8]?).map (fun byte => byte.toNat.testBit (index % 8)) = some bits[index]

inductive PayloadWireFor (body : KBytes) (length : Nat) :
    LogicalKind → Option Buffer → Payload → Prop where
  | boolean {buffer bits} :
      PackedBooleans length (Body.sliceBuffer body buffer) bits →
      PayloadWireFor body length .boolean (some buffer) (.boolean bits)
  | struct : PayloadWireFor body length (.wire .struct) none .struct
  | int32 {buffer words} :
      SignedWords 4 length (fun word => (Parquet.Plain.readUInt32Word word).toInt32)
        (Body.sliceBuffer body buffer) words →
      PayloadWireFor body length (.wire .int32) (some buffer) (.int32 words)
  | int64 {buffer words} :
      SignedWords 8 length (fun word => (Parquet.Plain.readUInt64Word word).toInt64)
        (Body.sliceBuffer body buffer) words →
      PayloadWireFor body length (.wire .int64) (some buffer) (.int64 words)
  | list {buffer offsets} :
      List.Forall₂ (fun slot value =>
        Body.offsetAt (Body.sliceBuffer body buffer) slot = some value)
        (List.range (length + 1)) offsets.toList →
      PayloadWireFor body length (.wire .list) (some buffer) (.list offsets)

abbrev PayloadWire (body : KBytes) (length : Nat) (kind : Wire.Kind) :=
  PayloadWireFor body length (.wire kind)

namespace PayloadWire
abbrev struct := @PayloadWireFor.struct
abbrev int32 := @PayloadWireFor.int32
abbrev int64 := @PayloadWireFor.int64
abbrev list := @PayloadWireFor.list
end PayloadWire

mutual

inductive ColumnWireWith {K L P : Type} (body : KBytes)
    (payloadWire : FieldNode → K → L → Presence → P → Prop)
    (visibility : Presence → P → Array Bool) :
    Array Bool → Field K → FieldLayout L → Column P → Prop where
  | node {visible name nullable kind fields node bitmap buffer layouts presence payload children} :
    PresenceWire body node bitmap nullable visible presence →
    payloadWire node kind buffer presence payload →
    ColumnsWireWith body payloadWire visibility (visibility presence payload) fields layouts children →
    ColumnWireWith body payloadWire visibility visible (.node name nullable kind fields)
      (.field node bitmap buffer layouts) (.node presence payload children)

inductive ColumnsWireWith {K L P : Type} (body : KBytes)
    (payloadWire : FieldNode → K → L → Presence → P → Prop)
    (visibility : Presence → P → Array Bool) :
    Array Bool → List (Field K) → List (FieldLayout L) → List (Column P) → Prop where
  | nil {visible} : ColumnsWireWith body payloadWire visibility visible [] [] []
  | cons {visible field fields layout layouts column columns} :
    ColumnWireWith body payloadWire visibility visible field layout column →
    ColumnsWireWith body payloadWire visibility visible fields layouts columns →
    ColumnsWireWith body payloadWire visibility visible (field :: fields) (layout :: layouts) (column :: columns)

end

abbrev standardPayloadWire {K : Type} [IpcKind K] (body : KBytes)
    (node : FieldNode) (kind : K) (buffer : Option Buffer) (_ : Presence) (payload : Payload) : Prop :=
  PayloadWireFor body node.length (IpcKind.logical kind) buffer payload

abbrev ColumnWire {K : Type} [IpcKind K] (body : KBytes) :=
  ColumnWireWith (K := K) body (standardPayloadWire body) childVisibility

abbrev ColumnsWire {K : Type} [IpcKind K] (body : KBytes) :=
  ColumnsWireWith (K := K) body (standardPayloadWire body) childVisibility

namespace ColumnWire
abbrev node {K : Type} [IpcKind K] {body : KBytes} :=
  @ColumnWireWith.node K (Option Buffer) Payload body (standardPayloadWire body) childVisibility
end ColumnWire

namespace ColumnsWire
abbrev nil {K : Type} [IpcKind K] {body : KBytes} :=
  @ColumnsWireWith.nil K (Option Buffer) Payload body (standardPayloadWire body) childVisibility
abbrev cons {K : Type} [IpcKind K] {body : KBytes} :=
  @ColumnsWireWith.cons K (Option Buffer) Payload body (standardPayloadWire body) childVisibility
end ColumnsWire

/-- A descriptor anywhere in the ordered checked layout. -/
def buffers (layout : FieldLayout) : List Buffer :=
  layout.buffers Option.toList

structure ObservationWire {K : Type} [IpcKind K] {limits : Batch.Limits} {schema : Schema K} {input : KBytes} {offset : Nat}
    (frame : Frame limits schema input offset) (observed : Observation) : Prop where
  frameWire : FrameWire frame
  rowCount : observed.rowCount = frame.header.rowCount
  columns : ColumnsWire frame.body (Array.replicate frame.header.rowCount true)
    schema.fields frame.layout.fields.layouts observed.columns
  absolute : ∀ buffer ∈ frame.layout.fields.layouts.flatMap buffers,
    (Body.sliceBuffer frame.body buffer).toList =
      (input.toList.drop (frame.bodyStart + buffer.offset)).take buffer.length

end

end Silmaril.Formats.Arrow.RecursiveSchema.Batch.Semantics
