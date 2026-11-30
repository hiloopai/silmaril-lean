module

public import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Semantics.Defs

/-! Positional logical rows of one checked recursive Arrow IPC batch.
Field names and declarations remain in the original schema. -/

namespace Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows

@[expose] public section

inductive Value where
  | boolean (value : Bool)
  | int32 (word : Int32)
  | int64 (word : Int64)
  | struct (fields : List (Option Value))
  | list (elements : List (Option Value))
  deriving BEq, Repr

abbrev Cell := Option Value
abbrev Row := List Cell

def Value.structCells : Value → Option Row
  | .struct fields => some fields
  | _ => none

def Value.listCells : Value → Option Row
  | .list elements => some elements
  | _ => none

structure Observation (V : Type := Value) where
  rowCount : Nat
  rows : List (List (Option V))
  deriving BEq, Repr

inductive SlotError where
  | depth (slot : Nat)
  | inaccessible (slot : Nat)
  | shape (slot : Nat)
  | offsets (slot : Nat)
  deriving DecidableEq, Repr

inductive Error where
  | source (cause : Semantics.Error)
  | row (index : Nat) (cause : SlotError)
  deriving DecidableEq, Repr

/-- Convert the physical signed columns once, so all subsequent slot
lookups are indexed even when a child belongs to a long List. -/
inductive IndexedPayload where
  | boolean (bits : Array Bool)
  | int32 (words : Array Int32)
  | int64 (words : Array Int64)
  | struct
  | list (offsets : Array Nat)

def IndexedPayload.ofPayload : Semantics.Payload → IndexedPayload
  | .boolean bits => .boolean bits.toArray
  | .int32 words => .int32 words.toArray
  | .int64 words => .int64 words.toArray
  | .struct => .struct
  | .list offsets => .list offsets

inductive IndexedColumn (I : Type := IndexedPayload) where
  | node (presence : Semantics.Presence) (payload : I) (children : List (IndexedColumn I))

def IndexedColumn.length {I : Type} : IndexedColumn I → Nat
  | .node presence _ _ => presence.valid.size

def IndexedColumn.ofColumnWith {P I : Type} (index : P → I) (column : Semantics.Column P) :
    IndexedColumn I :=
  match column with
  | .node presence payload children =>
    .node presence (index payload) (children.map (IndexedColumn.ofColumnWith index))

def IndexedColumn.ofColumn : Semantics.Column → IndexedColumn :=
  IndexedColumn.ofColumnWith IndexedPayload.ofPayload

inductive Branch (L : Type) where
  | leaf (payload : L)
  | struct
  | list (offsets : Array Nat)

/-- Nested traversal and visibility are shared. A profile supplies the
indexed payload classification and constructors of its logical values. -/
structure Projector (I L V : Type) where
  branch : I → Branch L
  leaf : L → Bool → Nat → Except SlotError V
  struct : List (Option V) → V
  list : List (Option V) → V

def readCellWith {I L V : Type} (projector : Projector I L V) :
    Nat → IndexedColumn I → Nat → Except SlotError (Option V)
  | 0, _, slot => .error (.depth slot)
  | depth + 1, .node presence payload children, slot => do
    if presence.visible[slot]? != some true then throw (.inaccessible slot)
    match presence.valid[slot]? with
    | none => throw (.inaccessible slot)
    | some false => return none
    | some true =>
      match projector.branch payload with
      | .leaf data => (projector.leaf data children.isEmpty slot).map some
      | .struct =>
        let values ← children.mapM fun child => readCellWith projector depth child slot
        return some (projector.struct values)
      | .list offsets =>
        let [child] := children | throw (.shape slot)
        let some lo := offsets[slot]? | throw (.offsets slot)
        let some hi := offsets[slot + 1]? | throw (.offsets slot)
        if hi < lo || child.length < hi then throw (.offsets slot)
        let values ← (List.range' lo (hi - lo)).mapM (readCellWith projector depth child)
        return some (projector.list values)

def indexedBranch : IndexedPayload → Branch IndexedPayload
  | .struct => .struct
  | .list offsets => .list offsets
  | payload => .leaf payload

/-- The existing indexed packed Boolean and signed leaf lookups. -/
def primitiveCell : IndexedPayload → Bool → Nat → Except SlotError Value
  | .boolean bits, true, slot => do
    let some bit := bits[slot]? | throw (.shape slot)
    return .boolean bit
  | .int32 words, _, slot => do
    let some word := words[slot]? | throw (.shape slot)
    return .int32 word
  | .int64 words, _, slot => do
    let some word := words[slot]? | throw (.shape slot)
    return .int64 word
  | _, _, slot => .error (.shape slot)

def standardProjector : Projector IndexedPayload IndexedPayload Value :=
  ⟨indexedBranch, primitiveCell, .struct, .list⟩

def readCell : Nat → IndexedColumn → Nat → Except SlotError Cell :=
  readCellWith standardProjector

/-- Materialize logical rows from physical columns. Each visible List
window is traversed once, and each physical leaf is indexed once. -/
def projectWith {P I L V : Type} (index : P → I) (projector : Projector I L V)
    (depth : Nat) (physical : Semantics.Observation P) : Except Error (Observation V) := do
  let columns := physical.columns.map (IndexedColumn.ofColumnWith index)
  let rows ← (List.range physical.rowCount).mapM fun index =>
    (columns.mapM fun column => readCellWith projector depth column index).mapError (.row index)
  return ⟨physical.rowCount, rows⟩

def project (depth : Nat) (physical : Semantics.Observation) : Except Error Observation :=
  projectWith IndexedPayload.ofPayload standardProjector depth physical

def decode {K : Type} [IpcKind K] {limits : Batch.Limits} {schema : Schema K} {input : KBytes} {offset : Nat}
    (frame : Frame limits schema input offset) : Except Error Observation := do
  let physical ← (Semantics.decode frame).mapError .source
  project limits.schema.depth physical

def readFirstFor (K : Type) [IpcKind K] (limits : Batch.Limits) (input : KBytes) :
    Except Error (First limits input K × Observation) := do
  let (first, physical) ← (Semantics.readFirstFor K limits input).mapError .source
  return (first, ← project limits.schema.depth physical)

def readFirst (limits : Batch.Limits) (input : KBytes) :
    Except Error (First limits input × Observation) :=
  readFirstFor Wire.Kind limits input

def Reached (presence : Semantics.Presence) (slot : Nat) : Prop :=
  presence.visible[slot]? = some true

def Present (presence : Semantics.Presence) (slot : Nat) : Prop :=
  Reached presence slot ∧ presence.valid[slot]? = some true

mutual

/-- Logical slots of the shared projector, with each position and window
tied to the physical column it visits. -/
inductive CellWireWith {I L V : Type} (projector : Projector I L V) :
    IndexedColumn I → Nat → Option V → Prop where
  | null {presence payload children slot} :
      Reached presence slot → presence.valid[slot]? = some false →
      CellWireWith projector (.node presence payload children) slot none
  | leaf {presence payload children slot data value} :
      Present presence slot → projector.branch payload = .leaf data →
      projector.leaf data children.isEmpty slot = .ok value →
      CellWireWith projector (.node presence payload children) slot (some value)
  | struct {presence payload children slot fields} :
      Present presence slot → projector.branch payload = .struct →
      CellsWireWith projector (children.map fun child => (child, slot)) fields →
      CellWireWith projector (.node presence payload children) slot (some (projector.struct fields))
  | list {presence payload offsets child slot lo hi elements} :
      Present presence slot → projector.branch payload = .list offsets →
      offsets[slot]? = some lo → offsets[slot + 1]? = some hi → lo ≤ hi →
      CellsWireWith projector ((List.range' lo (hi - lo)).map fun item => (child, item)) elements →
      CellWireWith projector (.node presence payload [child]) slot (some (projector.list elements))

inductive CellsWireWith {I L V : Type} (projector : Projector I L V) :
    List (IndexedColumn I × Nat) → List (Option V) → Prop where
  | nil : CellsWireWith projector [] []
  | cons {column slot rest cell cells} :
      CellWireWith projector column slot cell → CellsWireWith projector rest cells →
      CellsWireWith projector ((column, slot) :: rest) (cell :: cells)

end

structure ProjectionWireWith {P I L V : Type} (index : P → I) (projector : Projector I L V)
    (physical : Semantics.Observation P) (logical : Observation V) : Prop where
  rowCount : logical.rowCount = physical.rowCount
  positions : List.Forall₂ (fun slot row =>
    CellsWireWith projector (physical.columns.map fun column => (IndexedColumn.ofColumnWith index column, slot)) row)
    (List.range physical.rowCount) logical.rows

mutual

/-- An independent logical slot relation over the checked physical columns.
A null node has no premises about any of its descendants. -/
inductive CellWire : Semantics.Column → Nat → Cell → Prop where
  | null {presence payload children slot} :
      Reached presence slot →
      presence.valid[slot]? = some false →
      CellWire (.node presence payload children) slot none
  | boolean {presence bits slot value} :
      Present presence slot →
      bits[slot]? = some value →
      CellWire (.node presence (.boolean bits) []) slot (some (.boolean value))
  | int32 {presence words children slot word} :
      Present presence slot →
      words[slot]? = some word →
      CellWire (.node presence (.int32 words) children) slot (some (.int32 word))
  | int64 {presence words children slot word} :
      Present presence slot →
      words[slot]? = some word →
      CellWire (.node presence (.int64 words) children) slot (some (.int64 word))
  | struct {presence children slot values} :
      Present presence slot →
      CellsWire (children.map fun child => (child, slot)) values →
      CellWire (.node presence .struct children) slot (some (.struct values))
  | list {presence offsets child slot lo hi values} :
      Present presence slot →
      offsets[slot]? = some lo →
      offsets[slot + 1]? = some hi →
      lo ≤ hi →
      CellsWire ((List.range' lo (hi - lo)).map fun index => (child, index)) values →
      CellWire (.node presence (.list offsets) [child]) slot (some (.list values))

inductive CellsWire : List (Semantics.Column × Nat) → Row → Prop where
  | nil : CellsWire [] []
  | cons {column slot positions cell cells} :
      CellWire column slot cell →
      CellsWire positions cells →
      CellsWire ((column, slot) :: positions) (cell :: cells)

end

mutual

inductive CellFits {K : Type} [FieldKind K] : Field K → Cell → Prop where
  | null {name kind children} :
      CellFits (.node name true kind children) none
  | boolean {name nullable kind value} :
      FieldKind.isBoolean kind →
      CellFits (.node name nullable kind []) (some (.boolean value))
  | int32 {name nullable children word} :
      CellFits (.node name nullable (FieldKind.ofWire .int32) children) (some (.int32 word))
  | int64 {name nullable children word} :
      CellFits (.node name nullable (FieldKind.ofWire .int64) children) (some (.int64 word))
  | struct {name nullable children fields} :
      RowFits children fields →
      CellFits (.node name nullable (FieldKind.ofWire .struct) children) (some (.struct fields))
  | list {name nullable child elements} :
      RowFits (List.replicate elements.length child) elements →
      CellFits (.node name nullable (FieldKind.ofWire .list) [child]) (some (.list elements))

inductive RowFits {K : Type} [FieldKind K] : List (Field K) → Row → Prop where
  | nil : RowFits [] []
  | cons {field fields cell cells} :
      CellFits field cell →
      RowFits fields cells →
      RowFits (field :: fields) (cell :: cells)

end

structure ProjectionWire (physical : Semantics.Observation) (logical : Observation) : Prop where
  rowCount : logical.rowCount = physical.rowCount
  positions : List.Forall₂ (fun slot row =>
    CellsWire (physical.columns.map fun column => (column, slot)) row)
    (List.range physical.rowCount) logical.rows

/-- The logical relation composes with the physical witness for the very
same schema, frame, descriptor vectors and absolute original bytes. -/
structure ObservationWire {K : Type} [IpcKind K] {limits : Batch.Limits} {schema : Schema K} {input : KBytes} {offset : Nat}
    (frame : Frame limits schema input offset) (logical : Observation) : Prop where
  data : ∃ physical : Semantics.Observation,
    Semantics.ObservationWire frame physical ∧ ProjectionWire physical logical
  rowCount : logical.rowCount = frame.header.rowCount
  count : logical.rows.length = frame.header.rowCount
  typed : ∀ row ∈ logical.rows, RowFits schema.fields row

end

end Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows
