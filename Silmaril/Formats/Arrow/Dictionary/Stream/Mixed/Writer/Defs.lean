module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Writer

inductive FieldInput where
  | int32 (name : String) (nullable : Bool)
  | dictionary (field : Field) (base : DictionaryValues)

def FieldInput.field : FieldInput → MixedField
  | .int32 name nullable => .int32 name nullable
  | .dictionary field _ => .dictionary field

def FieldInput.base? : FieldInput → Option (Field × DictionaryValues)
  | .int32 .. => none
  | .dictionary field base => some (field, base)

inductive RecordColumn where
  | int32 (values : List (Option Int32))
  | indices (values : Indices)
  deriving DecidableEq, Repr

def RecordColumn.slots : RecordColumn → List (Option Int32)
  | .int32 values | .indices values => values

def originalColumn : ObservedColumn → RecordColumn
  | .int32 values => .int32 values
  | .dictionary batch => .indices batch.indices

/-- Fields and records are in schema order. Each dictionary field supplies its
full base in index order. The base frame order is a permutation of the IDs. -/
structure Input where
  columns : List FieldInput
  baseOrder : List Int
  records : List (List RecordColumn)

def Input.fields (input : Input) : List MixedField := input.columns.map FieldInput.field

def Input.bases (input : Input) : Many.Bases :=
  (input.columns.filterMap FieldInput.base?).map fun (field, base) => (field.id, base)

inductive Error where
  | shape (cause : Many.Writer.Error)
  | schemaKinds
  | columnKind (ordinal column : Nat)
  | readback (cause : Many.OpenError)
  | readbackMismatch
  deriving DecidableEq, Repr

def referenceColumn : FieldInput → RecordColumn → Option ObservedColumn
  | .int32 .., .int32 values => some (.int32 values)
  | .dictionary _ base, .indices indices =>
    (referenceExpand base indices).map fun values => .dictionary ⟨indices, values⟩
  | _, _ => none

def referenceBatch : List FieldInput → List RecordColumn → Option Batch
  | [], [] => some []
  | field :: fields, column :: columns => do
    return (← referenceColumn field column) :: (← referenceBatch fields columns)
  | _, _ => none

/-- Reference expansion in schema order using only the base supplied for
each dictionary column. Plain Int32 values pass through unchanged. -/
def reference (input : Input) : Option (List Batch) :=
  input.records.mapM (referenceBatch input.columns)

namespace Internal

open File.Writer.Internal (assembleStream fieldFragment fieldSize frame)
open MetadataWriter.Wire (fieldBytes messagePrefix)
open Many.Writer.Internal (baseFrames checkBaseBodies checkPhysicalRecord checkSchema orderBases physicalInput
  recordLimits schemaPayloadSizeWith schemaPayloadWith)

def flatFragment : MixedFlatField → Nat × KBytes
  | .plain field => (12, fieldBytes field)
  | .dictionary field => (16, fieldFragment field)

def flatFragmentSize : MixedFlatField → Nat
  | .plain field =>
    let size := 53 + field.name.utf8ByteSize
    size + Arrow.Writer.padding size
  | .dictionary field => fieldSize field

def asFlatField : MixedField → MixedFlatField
  | .int32 name nullable => .plain ⟨name, nullable, .int32⟩
  | .dictionary field => .dictionary field

def fragment (field : MixedField) : Nat × KBytes := flatFragment (asFlatField field)

def fragmentSize (field : MixedField) : Nat := flatFragmentSize (asFlatField field)

def flatSchemaPayload (fields : List MixedFlatField) : KBytes :=
  schemaPayloadWith (fields.map flatFragment)

def flatSchemaPayloadSize (fields : List MixedFlatField) : Nat :=
  schemaPayloadSizeWith (fields.map flatFragmentSize)

def flatSchemaFrame (fields : List MixedFlatField) : KBytes :=
  frame (messagePrefix 1 56 0 ++ flatSchemaPayload fields) KBytes.empty

def schemaFrame (fields : List MixedField) : KBytes :=
  flatSchemaFrame (fields.map asFlatField)

def checkShapeAndLimits (limits : Limits) (input : Input) : Except Error Unit := do
  if !(input.columns.drop limits.stream.ipc.fields).isEmpty then
    throw (.shape (.encoding (.wire (.limit .fields))))
  let fields := input.fields
  let dictionaries := input.columns.filterMap FieldInput.base?
  let width := fields.length
  if dictionaries.isEmpty || dictionaries.length == width then throw .schemaKinds
  let initial ← (checkSchema limits width (dictionaries.map Prod.fst)
    (48 + schemaPayloadSizeWith (fields.map fragmentSize))).mapError .shape
  let (initial, _) ← (checkBaseBodies limits width dictionaries initial
    (Many.Internal.recordFrameWork width)).mapError .shape
  let physical := fields.map MixedField.physical
  let mut budget := initial
  for record in input.records do
    budget ← (checkPhysicalRecord limits physical record RecordColumn.slots budget).mapError .shape

def expandColumn (ordinal column : Nat) : Mixed.Internal.Binding → RecordColumn →
    Except Error ObservedColumn
  | .int32, .int32 values => .ok (.int32 values)
  | .dictionary id base, .indices indices => do
    let values ← (Stream.Internal.expandFrom base indices 0).mapError (.shape ∘ .recordIndex ordinal id)
    return .dictionary ⟨indices, values⟩
  | _, _ => .error (.columnKind ordinal column)

def FieldInput.binding : FieldInput → Mixed.Internal.Binding
  | .int32 .. => .int32
  | .dictionary field base => .dictionary field.id base.toArray

def expandBatch (ordinal : Nat) : Nat → List Mixed.Internal.Binding → List RecordColumn →
    Except Error Batch
  | _, [], [] => .ok []
  | column, binding :: bindings, input :: columns => do
    return (← expandColumn ordinal column binding input) ::
      (← expandBatch ordinal (column + 1) bindings columns)
  | _, _, _ => .error (.shape (.encoding (.wire (.malformed .batchLayout))))

def expandRecords (bindings : List Mixed.Internal.Binding) :
    Nat → List (List RecordColumn) → Except Error (List Batch)
  | _, [] => .ok []
  | ordinal, record :: records => do
    return (← expandBatch ordinal 0 bindings record) :: (← expandRecords bindings (ordinal + 1) records)

def expectedRecords (input : Input) : Except Error (List Batch) :=
  expandRecords (input.columns.map FieldInput.binding) input.baseOrder.length input.records

def assemble (limits : Limits) (input : Input) (ordered : Many.Bases) : Except Error KBytes := do
  let fields := input.fields
  let width := fields.length
  let physical := fields.map MixedField.physical
  let first :: later ← (baseFrames limits width ordered).mapError .shape | throw .schemaKinds
  let records ← input.records.mapM fun record =>
    (FileWriter.emitRecord (recordLimits limits width) physical
      (physicalInput physical (record.map RecordColumn.slots))).mapError (.shape ∘ .encoding ∘ .wire)
  return assembleStream (schemaFrame fields) first (later ++ records)

def Readback (limits : Limits) (input : Input) (wire : KBytes) : Prop :=
  ∃ bases batches, orderBases input.baseOrder input.bases = some bases ∧
    expectedRecords input = .ok batches ∧
    Mixed.read limits wire = .ok ⟨input.fields, bases, batches, .eos (wire.len - 8)⟩

def emitChecked (limits : Limits) (input : Input) :
    Except Error {wire : KBytes // Readback limits input wire} := do
  checkShapeAndLimits limits input
  match ordered : orderBases input.baseOrder input.bases with
  | none => throw (.shape .baseOrder)
  | some bases =>
    match expanded : expectedRecords input with
    | .error cause => throw cause
    | .ok batches =>
      let bytes ← assemble limits input bases
      match checked : Mixed.read limits bytes with
      | .error cause => throw (.readback cause)
      | .ok trace =>
        let expected : Trace := ⟨input.fields, bases, batches, .eos (bytes.len - 8)⟩
        if exact : trace = expected then
          return ⟨bytes, bases, batches, ordered, expanded, checked.trans (congrArg Except.ok exact)⟩
        else throw .readbackMismatch

end Internal

/-- Emit Schema, full bases, records, and EOS. Return bytes after the public
mixed reader recovers the exact schema, bases and typed batches. -/
def emit (limits : Limits) (input : Input) : Except Error KBytes :=
  (Internal.emitChecked limits input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Writer
