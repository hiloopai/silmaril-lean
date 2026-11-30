module

public import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Batch.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows.Defs

/-! Logical recursive Binary rows over the checked physical frame. -/

namespace Silmaril.Formats.Arrow.RecursiveSchema.Binary.Rows

open RecursiveSchema.Batch.Rows (Branch Projector IndexedPayload SlotError)

@[expose] public section

inductive Value where
  | boolean (value : Bool)
  | int32 (word : Int32)
  | int64 (word : Int64)
  | binary (bytes : List UInt8)
  | struct (fields : List (Option Value))
  | list (elements : List (Option Value))
  deriving BEq, Repr

abbrev Cell := Option Value
abbrev Row := List Cell
abbrev Observation := RecursiveSchema.Batch.Rows.Observation Value

inductive CellFits : Field Kind → Cell → Prop where
  | null {name kind children} : CellFits (.node name true kind children) none
  | boolean {name nullable value} : CellFits (.node name nullable .boolean []) (some (.boolean value))
  | int32 {name nullable word} : CellFits (.node name nullable (.wire .int32) []) (some (.int32 word))
  | int64 {name nullable word} : CellFits (.node name nullable (.wire .int64) []) (some (.int64 word))
  | binary {name nullable bytes} : CellFits (.node name nullable .binary []) (some (.binary bytes))
  | struct {name nullable children fields} :
      List.Forall₂ CellFits children fields →
      CellFits (.node name nullable (.wire .struct) children) (some (.struct fields))
  | list {name nullable child elements} :
      List.Forall₂ CellFits (List.replicate elements.length child) elements →
      CellFits (.node name nullable (.wire .list) [child]) (some (.list elements))

abbrev RowFits := List.Forall₂ CellFits

abbrev Indexed := Sum IndexedPayload (Array (Option KBytes))

def index : Batch.Payload → Indexed
  | .standard payload => .inl (IndexedPayload.ofPayload payload)
  | .binary values => .inr values.toArray

def branch : Indexed → Branch Indexed
  | .inl .struct => .struct
  | .inl (.list offsets) => .list offsets
  | payload => .leaf payload

def readLeaf (payload : Indexed) (noChildren : Bool) (slot : Nat) : Except SlotError Value :=
  match payload with
  | .inl primitive => do
    match ← RecursiveSchema.Batch.Rows.primitiveCell primitive noChildren slot with
    | .boolean value => return .boolean value
    | .int32 word => return .int32 word
    | .int64 word => return .int64 word
    | _ => throw (.shape slot)
  | .inr binary => do
    if !noChildren then throw (.shape slot)
    let some (some bytes) := binary[slot]? | throw (.shape slot)
    return .binary bytes.toList

def projector : Projector Indexed Indexed Value := ⟨branch, readLeaf, .struct, .list⟩

inductive Error where
  | source (cause : Batch.Error)
  | row (cause : RecursiveSchema.Batch.Rows.Error)
  | declaration (row : Nat)
  deriving DecidableEq, Repr

private def checkCells
    (check : (field : Field Kind) → (cell : Cell) → Option (PLift (CellFits field cell))) :
    (fields : List (Field Kind)) → (cells : Row) → Option (PLift (RowFits fields cells))
  | [], [] => some ⟨.nil⟩
  | field :: fields, cell :: cells => do
    let head ← check field cell
    let tail ← checkCells check fields cells
    return ⟨.cons head.down tail.down⟩
  | _, _ => none

private def checkCell : (depth : Nat) → (field : Field Kind) → (cell : Cell) →
    Option (PLift (CellFits field cell))
  | 0, _, _ => none
  | _ + 1, .node _ true _ _, none => some ⟨.null⟩
  | _ + 1, .node _ _ .binary [], some (.binary _) => some ⟨.binary⟩
  | _ + 1, .node _ _ .boolean [], some (.boolean _) => some ⟨.boolean⟩
  | _ + 1, .node _ _ (.wire .int32) [], some (.int32 _) => some ⟨.int32⟩
  | _ + 1, .node _ _ (.wire .int64) [], some (.int64 _) => some ⟨.int64⟩
  | depth + 1, .node _ _ (.wire .struct) children, some (.struct cells) => do
    let checked ← checkCells (checkCell depth) children cells
    return ⟨.struct checked.down⟩
  | depth + 1, .node _ _ (.wire .list) [child], some (.list cells) => do
    let checked ← checkCells (checkCell depth) (List.replicate cells.length child) cells
    return ⟨.list checked.down⟩
  | _, _, _ => none

end

/-- Check declaration typing once on the full source observation, before
any positional Events view. This check preserves every decoded cell. -/
public def checkRows (depth : Nat) (fields : List (Field Kind)) :
    (position : Nat) → (rows : List Row) → Except Error (PLift (∀ row ∈ rows, RowFits fields row))
  | _, [] => .ok ⟨by simp⟩
  | position, row :: rows => do
    let some head := checkCells (checkCell depth) fields row | throw (.declaration position)
    let tail ← checkRows depth fields (position + 1) rows
    return ⟨fun value member => (List.mem_cons.mp member).elim
      (fun same => same ▸ head.down) (tail.down value)⟩

@[expose] public section

structure Checked (schema : Schema) where
  observed : Observation
  typed : ∀ row ∈ observed.rows, RowFits schema.fields row

def decode {limits : Batch.Limits} {schema : Schema} {input : KBytes} {offset : Nat}
    (frame : Batch.Frame limits schema input offset) : Except Error (Checked schema) := do
  let physical ← (Batch.decode frame).mapError .source
  let observed ← (RecursiveSchema.Batch.Rows.projectWith index projector limits.schema.depth physical).mapError .row
  let checked ← checkRows limits.schema.depth schema.fields 0 observed.rows
  return ⟨observed, checked.down⟩

structure ObservationWire {limits : Batch.Limits} {schema : Schema} {input : KBytes} {offset : Nat}
    (frame : Batch.Frame limits schema input offset) (observed : Observation) : Prop where
  data : ∃ physical, Batch.ObservationWire frame physical ∧
    RecursiveSchema.Batch.Rows.ProjectionWireWith index projector physical observed
  rowCount : observed.rowCount = frame.header.rowCount
  count : observed.rows.length = observed.rowCount
  typed : ∀ row ∈ observed.rows, RowFits schema.fields row

end

end Silmaril.Formats.Arrow.RecursiveSchema.Binary.Rows
