module

public import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Defs
public import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Kind.Defs
public import Silmaril.Formats.Arrow.StreamWriter.Defs

/-! Native schema-only V5 IPC for the recursive Boolean, signed integer, Struct and
List profiles. Sizing and field-budget checks run before byte construction. -/

namespace Silmaril.Formats.Arrow.RecursiveSchema.Writer

@[expose] public section

def kindOfLogical : LogicalKind → Binary.Kind
  | .wire kind => .wire kind
  | .boolean => .boolean

def kindArity : Binary.Kind → Nat → Bool
  | .wire kind => validArity kind
  | .boolean | .binary => (· == 0)

namespace Wire

open MetadataWriter.Wire (words halfwords pad fieldOffsets messagePrefix schemaPayloadOf)

def typeFragmentWith : Binary.Kind → KBytes
  | .wire .int32 => words [halfwords 8 12, halfwords 4 8, 8, 32, 1]
  | .wire .int64 => words [halfwords 8 12, halfwords 4 8, 8, 64, 1]
  | .wire .struct | .wire .list | .boolean | .binary => words [halfwords 4 4, 0, 8, 0, 0]

def typeFragmentFor (kind : LogicalKind) : KBytes := typeFragmentWith (kindOfLogical kind)

abbrev typeFragment (kind : RecursiveSchema.Wire.Kind) := typeFragmentFor (.wire kind)

def typeTag : LogicalKind → Nat
  | .wire kind => kind.tag
  | .boolean => 6

/-- Include the string length and terminator only for an explicitly present name. -/
def nameSize : Option String → Nat
  | none => 0
  | some name => 5 + name.utf8ByteSize

def nameFragment : Option String → KBytes
  | none => KBytes.empty
  | some name =>
    words [name.utf8ByteSize] ++
      (Arrow.Writer.emitWords 1 (name.toByteArray.data.toList.map UInt8.toNat) ++ KBytes.zeros 1)

def vectorEnd (children : Nat) : Nat :=
  72 + 4 * children

/-- Bytes in this field before any child fragment, including its optional
name, child-reference vector, and alignment padding. -/
def fieldPrefixSize (name : Option String) (children : Nat) : Nat :=
  let size := vectorEnd children + nameSize name
  size + Arrow.Writer.padding size

/-- The shared vector builder targets the table at byte 12 of a fragment.
The Field vtable follows the object at byte 32 and its signed displacement
is −20. The type table is at byte 56 and the child vector starts at 68. -/
def fieldHeaderWith (name : Option String) (nullable : Bool) (kind : Binary.Kind)
    (children : Nat) : KBytes :=
  let nameRef := if name.isSome then vectorEnd children - 16 else 0
  let nameSlot := if name.isSome then 4 else 0
  let nullableTag := (if nullable then 1 else 0) + kind.tag * 256
  words [0, 0, 0, 2^32 - 20, nameRef, nullableTag, 32, 40,
    halfwords 16 20, halfwords nameSlot 8, halfwords 9 12, halfwords 0 16] ++ typeFragmentWith kind

def fieldHeaderFor (name : Option String) (nullable : Bool) (kind : LogicalKind)
    (children : Nat) : KBytes :=
  fieldHeaderWith name nullable (kindOfLogical kind) children

abbrev fieldHeader (name : Option String) (nullable : Bool) (kind : RecursiveSchema.Wire.Kind) :=
  fieldHeaderFor name nullable (.wire kind)

def fieldPrefixWith (name : Option String) (nullable : Bool) (kind : Binary.Kind)
    (children : List KBytes) : KBytes :=
  let offsets := fieldOffsets 72 (fieldPrefixSize name children.length) children
  pad (fieldHeaderWith name nullable kind children.length ++
    (words (children.length :: offsets) ++ nameFragment name))

def fieldPrefixFor (name : Option String) (nullable : Bool) (kind : LogicalKind)
    (children : List KBytes) : KBytes :=
  fieldPrefixWith name nullable (kindOfLogical kind) children

abbrev fieldPrefix (name : Option String) (nullable : Bool) (kind : RecursiveSchema.Wire.Kind) :=
  fieldPrefixFor name nullable (.wire kind)

def fieldFragmentWith {K : Type} (select : K → Binary.Kind) (field : Field K) : KBytes :=
  match field with
  | .node name nullable kind fields =>
    let children := fields.map (fieldFragmentWith select)
    fieldPrefixWith name nullable (select kind) children ++ children.foldr (· ++ ·) KBytes.empty

def fieldFragmentFor {K : Type} [IpcKind K] (field : Field K) : KBytes :=
  fieldFragmentWith (kindOfLogical ∘ IpcKind.logical) field

abbrev fieldFragment := fieldFragmentFor (K := RecursiveSchema.Wire.Kind)

def fieldSize {K : Type} (field : Field K) : Nat :=
  match field with
  | .node name _ _ children =>
    fieldPrefixSize name children.length + (children.map fieldSize).sum

def schemaPrefixSize (roots : Nat) : Nat :=
  let size := 20 + 4 * roots
  48 + size + Arrow.Writer.padding size

def metadataSize {K : Type} (schema : Schema K) : Nat :=
  schemaPrefixSize schema.fields.length + (schema.fields.map fieldSize).sum

def metadataWith {K : Type} (select : K → Binary.Kind) (schema : Schema K) : KBytes :=
  messagePrefix 1 56 0 ++ schemaPayloadOf (schema.fields.map (fieldFragmentWith select))

def metadataFor {K : Type} [IpcKind K] (schema : Schema K) : KBytes :=
  metadataWith (kindOfLogical ∘ IpcKind.logical) schema

abbrev metadata := metadataFor (K := RecursiveSchema.Wire.Kind)

end Wire

inductive Error where
  | arity (ordinal : Nat) (kind : RecursiveSchema.Wire.Kind) (children : Nat)
  | booleanArity (ordinal children : Nat)
  | binaryArity (ordinal children : Nat)
  | depth (ordinal : Nat)
  | fields (ordinal : Nat)
  | offsetLimit (bytes : Nat)
  | metadataLimit (bytes : Nat)
  | readback (cause : Stream.Error)
  | readbackMismatch
  deriving DecidableEq, Repr

structure Budget where
  fields : Nat
  bytes : Nat
  deriving DecidableEq, Repr

/-- The metadata limit also bounds each unsigned forward reference and
string or vector extent. V5 modern framing uses a signed 32-bit length. -/
def checkSize (limits : Limits) (bytes : Nat) : Except Error Unit :=
  if bytes ≥ 2^31 then .error (.offsetLimit bytes)
  else if bytes > limits.ipc.metadataBytes then .error (.metadataLimit bytes)
  else .ok ()

def planFields {K : Type} (visit : Field K → Budget → Except Error Budget) :
    List (Field K) → Budget → Except Error Budget
  | [], budget => .ok budget
  | field :: tail, budget => do
    let next ← visit field budget
    planFields visit tail next

def planFieldWith {K : Type} (select : K → Binary.Kind) (limits : Limits) : Nat → Field K → Budget → Except Error Budget
  | 0, _, budget => .error (.depth budget.fields)
  | depth + 1, .node name _ kind children, budget => do
    if budget.fields ≥ limits.ipc.fields then throw (.fields budget.fields)
    let count := children.length
    let kind := select kind
    if !kindArity kind count then
      throw (match kind with
        | .wire kind => .arity budget.fields kind count
        | .boolean => .booleanArity budget.fields count
        | .binary => .binaryArity budget.fields count)
    let bytes := budget.bytes + Wire.fieldPrefixSize name count
    checkSize limits bytes
    planFields (planFieldWith select limits depth) children ⟨budget.fields + 1, bytes⟩

def planFieldFor {K : Type} [IpcKind K] (limits : Limits) :=
  planFieldWith (kindOfLogical ∘ IpcKind.logical (K := K)) limits

abbrev planField := planFieldFor (K := RecursiveSchema.Wire.Kind)

def planWith {K : Type} (select : K → Binary.Kind) (limits : Limits) (schema : Schema K) : Except Error Budget := do
  let bytes := Wire.schemaPrefixSize schema.fields.length
  checkSize limits bytes
  planFields (planFieldWith select limits limits.depth) schema.fields ⟨0, bytes⟩

def planFor {K : Type} [IpcKind K] (limits : Limits) (schema : Schema K) : Except Error Budget :=
  planWith (kindOfLogical ∘ IpcKind.logical) limits schema

abbrev plan := planFor (K := RecursiveSchema.Wire.Kind)

/-- Serialize the bodyless Schema frame for use at the front of a stream. -/
def serializeFrameWith {K : Type} (select : K → Binary.Kind) (limits : Limits) (schema : Schema K) :
    Except Error KBytes := do
  let budget ← planWith select limits schema
  return StreamWriter.envelopeBytes budget.bytes ++ Wire.metadataWith select schema

def serializeFrameFor {K : Type} [IpcKind K] (limits : Limits) (schema : Schema K) : Except Error KBytes :=
  serializeFrameWith (kindOfLogical ∘ IpcKind.logical) limits schema

abbrev serializeFrame := serializeFrameFor (K := RecursiveSchema.Wire.Kind)

/-- Emit one bodyless Schema message and the explicit modern EOS. -/
def serialize (limits : Limits) (schema : Schema) : Except Error KBytes := do
  let budget ← plan limits schema
  return StreamWriter.envelopeBytes budget.bytes ++ (Wire.metadata schema ++ StreamWriter.eos)

def equalFields {K : Type} (equal : Field K → Field K → Bool) :
    List (Field K) → List (Field K) → Bool
  | [], [] => true
  | left :: lefts, right :: rights => equal left right && equalFields equal lefts rights
  | _, _ => false

def equalFieldFor {K : Type} [DecidableEq K] : Nat → Field K → Field K → Bool
  | 0, _, _ => false
  | depth + 1, .node name nullable kind children, .node otherName otherNullable otherKind otherChildren =>
    name == otherName && nullable == otherNullable && decide (kind = otherKind) &&
      equalFields (equalFieldFor depth) children otherChildren

abbrev equalField := equalFieldFor (K := RecursiveSchema.Wire.Kind)

def agrees (depth : Nat) (schema : Schema) (decoded : Stream.Trace) : Bool :=
  equalFields (equalField depth) decoded.schema.fields schema.fields &&
    decoded.batches.isEmpty && decoded.terminal == .eos 0 decoded.schemaEnd

/-- Certify the real IPC bytes using the unchanged native recursive reader. -/
def emit (limits : Limits) (schema : Schema) : Except Error KBytes := do
  let bytes ← serialize limits schema
  let decoded ← (Stream.read { schema := limits } bytes).mapError .readback
  if agrees limits.depth schema decoded then return bytes else throw .readbackMismatch

/-- An emitted carrier contains exactly the planned metadata and an EOS
marker, and the native reader recovers the admitted recursive schema. -/
structure EmissionWire (limits : Limits) (schema : Schema) (bytes : KBytes) : Prop where
  construction : ∃ budget, plan limits schema = .ok budget ∧
    budget.bytes = Wire.metadataSize schema ∧ budget.bytes = (Wire.metadata schema).len ∧
    budget.bytes < 2^31 ∧ budget.bytes ≤ limits.ipc.metadataBytes ∧
    bytes = StreamWriter.envelopeBytes budget.bytes ++ (Wire.metadata schema ++ StreamWriter.eos)
  readback : ∃ offset,
    Stream.read { schema := limits } bytes = .ok ⟨schema, offset, [], .eos 0 offset⟩ ∧
    EnvelopeWire limits.ipc bytes.toList offset .eos ∧ offset + 8 = bytes.len

end

end Silmaril.Formats.Arrow.RecursiveSchema.Writer
