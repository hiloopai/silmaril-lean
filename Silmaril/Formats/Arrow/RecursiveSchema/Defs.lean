module

public import Silmaril.Formats.Arrow.Metadata.Defs

/-! A checked schema-only Arrow IPC V5 profile for signed Int32 and Int64,
Struct and List. The existing flat and fixed-shape readers remain independent. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.RecursiveSchema

/-- Abstract declarations may use kinds beyond the signed V5 wire profile. -/
class FieldKind (K : Type) where
  ofWire : Wire.Kind → K
  isBoolean : K → Prop

instance : FieldKind Wire.Kind where
  ofWire := id
  isBoolean := fun _ => False

@[simp] theorem wireKind_ofWire (kind : Wire.Kind) : (FieldKind.ofWire kind : Wire.Kind) = kind := rfl

inductive LogicalKind where
  | wire (kind : Wire.Kind)
  | boolean
  deriving DecidableEq, BEq, Repr

instance : FieldKind LogicalKind where
  ofWire := .wire
  isBoolean := (· = .boolean)

inductive Field (K : Type := Wire.Kind) where
  | node (name : Option String) (nullable : Bool) (kind : K) (children : List (Field K))
  deriving BEq, Repr

structure Schema (K : Type := Wire.Kind) where
  fields : List (Field K)
  deriving BEq, Repr

structure Limits where
  ipc : Arrow.Limits := {}
  /-- Maximum number of Fields on a path, with root Fields at depth one. -/
  depth : Nat := 32
  deriving Repr

inductive Error where
  | envelope (cause : Arrow.Error)
  | expectedSchema
  | metadata (cause : Arrow.Error)
  | offset (word : Nat) (cause : Arrow.Error)
  | field (position : Nat) (cause : Arrow.Error)
  | arity (position : Nat) (kind : Wire.Kind) (actual : Nat)
  | booleanArity (position actual : Nat)
  | binaryArity (position actual : Nat)
  | depth (position : Nat)
  | fields (position : Nat)
  deriving DecidableEq, Repr

def validArity (kind : Wire.Kind) (count : Nat) : Bool :=
  match kind with
  | .int32 | .int64 => count == 0
  | .list => count == 1
  | .struct => true

/-- The original Field table selects a kind; the same kind determines the
record layout. The signed and mixed entry points use distinct admissions. -/
class IpcKind (K : Type) extends FieldKind K where
  header : KBytes → Nat → Except Arrow.Error (Wire.FieldHeader K)
  logical : K → LogicalKind
  wireKind {kind : K} {wire : Wire.Kind} : logical kind = .wire wire → kind = ofWire wire
  booleanKind {kind : K} : logical kind = .boolean → isBoolean kind

instance : IpcKind Wire.Kind where
  toFieldKind := inferInstance
  header := Wire.fieldHeader
  logical := LogicalKind.wire
  wireKind := LogicalKind.wire.inj
  booleanKind := fun impossible => LogicalKind.noConfusion impossible

instance : IpcKind LogicalKind where
  toFieldKind := inferInstance
  header := Wire.fieldHeaderFor .wire (some .boolean)
  logical := id
  wireKind := id
  booleanKind := id

def logicalArity : LogicalKind → Nat → Bool
  | .wire kind => validArity kind
  | .boolean => fun count => count == 0

def arityError (position : Nat) (kind : LogicalKind) (actual : Nat) : Error :=
  match kind with
  | .wire kind => .arity position kind actual
  | .boolean => .booleanArity position actual

/-- Schema admission selects a checked local Field and its permitted arity.
A batch-capable IPC kind supplies this capability, and a schema-only kind
can supply it independently. -/
class SchemaKind (K : Type) where
  header : KBytes → Nat → Except Arrow.Error (Wire.FieldHeader K)
  arity : K → Nat → Bool
  arityError : Nat → K → Nat → Error

instance {K : Type} [IpcKind K] : SchemaKind K where
  header := IpcKind.header
  arity kind := logicalArity (IpcKind.logical kind)
  arityError position kind := arityError position (IpcKind.logical kind)

/-- Walk a checked vector in original slot order. Each sibling receives the
budget left by the preceding sibling's entire subtree. -/
def readFieldsAt {K : Type} (bytes : KBytes) (readField : Nat → Nat → Except Error (Field K × Nat)) :
    Nat → Nat → Nat → Except Error (List (Field K) × Nat)
  | 0, _, remaining => .ok ([], remaining)
  | count + 1, word, remaining => do
    let position ← (Wire.fieldOffset bytes word).mapError (.offset word)
    let (field, remaining) ← readField position remaining
    let (fields, remaining) ← readFieldsAt bytes readField count (word + 4) remaining
    return (field :: fields, remaining)

def readFieldAtFor {K : Type} [SchemaKind K] (bytes : KBytes) : Nat → Nat → Nat → Except Error (Field K × Nat)
  | 0, position, _ => .error (.depth position)
  | _ + 1, position, 0 => .error (.fields position)
  | depth + 1, position, remaining + 1 => do
    let header ← (SchemaKind.header (K := K) bytes position).mapError (.field position)
    if !SchemaKind.arity header.kind header.childrenCount then
      throw (SchemaKind.arityError position header.kind header.childrenCount)
    let (children, remaining) ← readFieldsAt bytes (readFieldAtFor bytes depth)
      header.childrenCount header.childrenFirst remaining
    return (.node header.name header.nullable header.kind children, remaining)

def readFieldAt (bytes : KBytes) : Nat → Nat → Nat → Except Error (Field × Nat) :=
  readFieldAtFor bytes

/-- Read one original padded V5 Schema message. `limits.ipc.fields` counts
every Field occurrence, including descendants and any repeated references. -/
def readMessageFor (K : Type) [SchemaKind K] (limits : Limits) (bytes : KBytes) : Except Error (Schema K) := do
  let (first, count) ← (Wire.rootFields limits.ipc bytes).mapError .metadata
  let (fields, _) ← readFieldsAt bytes (readFieldAtFor bytes limits.depth)
    count first limits.ipc.fields
  return ⟨fields⟩

def readMessage (limits : Limits) (bytes : KBytes) : Except Error Schema :=
  readMessageFor Wire.Kind limits bytes

/-- Read the initial modern Schema frame; the returned byte offset is the
end of the padded metadata. Subsequent frames are outside this profile. -/
def readFrameFor (K : Type) [SchemaKind K] (limits : Limits) (input : KBytes) : Except Error (Schema K × Nat) := do
  if !input.wf then throw (.envelope (.malformed .source))
  let envelope ← (Arrow.readEnvelope limits.ipc input 0).mapError .envelope
  let .metadata size := envelope | throw .expectedSchema
  let schema ← readMessageFor K limits (input.slice 8 size)
  return (schema, 8 + size)

def readFrame (limits : Limits) (input : KBytes) : Except Error (Schema × Nat) :=
  readFrameFor Wire.Kind limits input

/-- Successful schema admission certifies the immutable carrier for later frames. -/
theorem readFrameFor_source {K : Type} [SchemaKind K] {limits : Limits} {input : KBytes}
    {result : Schema K × Nat} (accepted : readFrameFor K limits input = .ok result) : input.wf = true := by
  cases wf : input.wf <;> simp [readFrameFor, wf, throw, bind, Except.bind] at accepted ⊢

theorem readFrame_source {limits : Limits} {input : KBytes} {result : Schema × Nat}
    (accepted : readFrame limits input = .ok result) : input.wf = true :=
  readFrameFor_source accepted

mutual

/-- The original Field table fixes this node's local metadata and child
vector. Every child is checked at a strictly smaller depth. -/
inductive FieldWire {K : Type} [SchemaKind K] (bytes : KBytes) : Nat → Nat → Field K → Nat → Prop where
  | node {depth position header children used} :
      SchemaKind.header bytes position = .ok header →
      SchemaKind.arity header.kind header.childrenCount = true →
      FieldsWire bytes depth header.childrenFirst header.childrenCount children used →
      FieldWire bytes (depth + 1) position
        (.node header.name header.nullable header.kind children) (used + 1)

/-- Each vector element binds to the table referenced by its own original
offset word. The last index counts field occurrences, including descendants. -/
inductive FieldsWire {K : Type} [SchemaKind K] (bytes : KBytes) : Nat → Nat → Nat → List (Field K) → Nat → Prop where
  | nil {depth word} : FieldsWire bytes depth word 0 [] 0
  | cons {depth word count position field fields usedHead usedTail} :
      Wire.fieldOffset bytes word = .ok position →
      FieldWire bytes depth position field usedHead →
      FieldsWire bytes depth (word + 4) count fields usedTail →
      FieldsWire bytes depth word (count + 1) (field :: fields) (usedHead + usedTail)

end

/-- Bind the ordered AST to the original Schema vector and bound the total
number of Field occurrences across that vector and all of its descendants. -/
def SchemaWire {K : Type} [SchemaKind K] (limits : Limits) (bytes : KBytes) (schema : Schema K) : Prop :=
  ∃ first count used,
    Wire.rootFields limits.ipc bytes = .ok (first, count) ∧
    FieldsWire bytes limits.depth first count schema.fields used ∧ used ≤ limits.ipc.fields

end Silmaril.Formats.Arrow.RecursiveSchema
