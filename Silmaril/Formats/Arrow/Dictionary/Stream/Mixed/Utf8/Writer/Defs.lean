module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Writer.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.Writer

inductive FieldInput where
  | plain (field : Arrow.Field)
  | dictionary (field : Field) (base : DictionaryValues)

def FieldInput.field : FieldInput → MixedFlatField
  | .plain field => .plain field
  | .dictionary field _ => .dictionary field

def FieldInput.base? : FieldInput → Option (Field × DictionaryValues)
  | .plain _ => none
  | .dictionary field base => some (field, base)

inductive RecordColumn where
  | int32 (values : List (Option Int32))
  | utf8 (values : List (Option String))
  | indices (values : Indices)
  deriving DecidableEq, Repr

def RecordColumn.physical : RecordColumn → Arrow.Writer.ColumnValues
  | .int32 values | .indices values => .int32 values
  | .utf8 values => .utf8 values

/-- Recover the original physical values and null slots, including signed
dictionary indices before they were expanded. -/
def originalPhysical : ObservedColumn → Column
  | .plain values => values
  | .dictionary batch => batch.indices.map (Option.map Value.int32)

/-- Schema and record columns share the caller's field order. Each dictionary
field supplies its one full base. Base frames follow the explicit ID order. -/
structure Input where
  columns : List FieldInput
  baseOrder : List Int
  records : List (List RecordColumn)

def Input.fields (input : Input) : List MixedFlatField := input.columns.map FieldInput.field

def Input.bases (input : Input) : Many.Bases :=
  (input.columns.filterMap FieldInput.base?).map fun (field, base) => (field.id, base)

abbrev Error := Mixed.Writer.Error

def referenceColumn : FieldInput → RecordColumn → Option ObservedColumn
  | .plain ⟨_, _, .int32⟩, .int32 values => some (.plain (values.map (Option.map Value.int32)))
  | .plain ⟨_, _, .utf8⟩, .utf8 values => some (.plain (values.map (Option.map Value.utf8)))
  | .dictionary _ base, .indices indices =>
    (referenceExpand base indices).map fun values => .dictionary ⟨indices, values⟩
  | _, _ => none

def referenceBatch : List FieldInput → List RecordColumn → Option Batch
  | [], [] => some []
  | field :: fields, column :: columns => do
    return (← referenceColumn field column) :: (← referenceBatch fields columns)
  | _, _ => none

/-- Interpret record indices against the supplied base for their schema field.
Plain columns retain their typed values and nulls. -/
def reference (input : Input) : Option (List Batch) :=
  input.records.mapM (referenceBatch input.columns)

namespace Internal

open File.Writer.Internal (assembleStream)
open Many.Writer.Internal (Budget baseFrames checkBaseBodies checkPhysicalRecordWith checkSchema
  orderBases physicalBatchInput recordLimits)
open Mixed.Writer.Internal (flatSchemaFrame flatSchemaPayloadSize)

def checkBasesWith (limits : Limits) (columns : List FieldInput) (reserveWork : Nat → Nat → Nat) :
    Except Error (Budget × Nat) := do
  if !(columns.drop limits.stream.ipc.fields).isEmpty then
    throw (.shape (.encoding (.wire (.limit .fields))))
  let fields := columns.map FieldInput.field
  let dictionaries := columns.filterMap FieldInput.base?
  let width := fields.length
  if dictionaries.isEmpty || dictionaries.length == width then throw .schemaKinds
  let initial ← (checkSchema limits width (dictionaries.map Prod.fst)
    (48 + flatSchemaPayloadSize fields)).mapError .shape
  (checkBaseBodies limits width dictionaries initial (reserveWork width dictionaries.length)).mapError .shape

def checkRecords (limits : Limits) (fields : List MixedFlatField) (records : List (List RecordColumn))
    (initial : Budget) : Except Error Budget := do
  let physical := fields.map MixedFlatField.physical
  let buffers := (fields.map arity).sum
  let mut budget := initial
  for record in records do
    budget ← (checkPhysicalRecordWith limits physical buffers record RecordColumn.physical budget).mapError .shape
  return budget

def checkShapeAndLimits (limits : Limits) (input : Input) : Except Error Unit := do
  let (initial, _) ← checkBasesWith limits input.columns (fun width _ => Many.Internal.recordFrameWork width)
  let _ ← checkRecords limits input.fields input.records initial
  return ()

inductive Binding where
  | plain (kind : FieldType)
  | dictionary (id : Int) (entries : Array (Option String))

def FieldInput.binding : FieldInput → Binding
  | .plain field => .plain field.type
  | .dictionary field base => .dictionary field.id base.toArray

def expandColumn (ordinal column : Nat) : Binding → RecordColumn → Except Error ObservedColumn
  | .plain .int32, .int32 values => .ok (.plain (values.map (Option.map Value.int32)))
  | .plain .utf8, .utf8 values => .ok (.plain (values.map (Option.map Value.utf8)))
  | .dictionary id base, .indices indices => do
    let values ← (Stream.Internal.expandFrom base indices 0).mapError (.shape ∘ .recordIndex ordinal id)
    return .dictionary ⟨indices, values⟩
  | _, _ => .error (.columnKind ordinal column)

def expandBatch (ordinal : Nat) : Nat → List Binding → List RecordColumn → Except Error Batch
  | _, [], [] => .ok []
  | column, binding :: bindings, input :: columns => do
    return (← expandColumn ordinal column binding input) ::
      (← expandBatch ordinal (column + 1) bindings columns)
  | _, _, _ => .error (.shape (.encoding (.wire (.malformed .batchLayout))))

def expandRecords (bindings : List Binding) : Nat → List (List RecordColumn) → Except Error (List Batch)
  | _, [] => .ok []
  | ordinal, record :: records => do
    return (← expandBatch ordinal 0 bindings record) :: (← expandRecords bindings (ordinal + 1) records)

def expectedRecords (input : Input) : Except Error (List Batch) :=
  expandRecords (input.columns.map FieldInput.binding) input.baseOrder.length input.records

def recordFrames (limits : Limits) (fields : List MixedFlatField) (records : List (List RecordColumn)) :
    Except Error (List FileWriter.RecordFrame) :=
  let width := fields.length
  let physical := fields.map MixedFlatField.physical
  records.mapM fun record =>
    (FileWriter.emitRecord (recordLimits limits width) physical
      (physicalBatchInput physical (record.map RecordColumn.physical))).mapError (.shape ∘ .encoding ∘ .wire)

def assemble (limits : Limits) (input : Input) (ordered : Many.Bases) : Except Error KBytes := do
  let fields := input.fields
  let first :: later ← (baseFrames limits fields.length ordered).mapError .shape | throw .schemaKinds
  let records ← recordFrames limits fields input.records
  return assembleStream (flatSchemaFrame fields) first (later ++ records)

def Readback (limits : Limits) (input : Input) (wire : KBytes) : Prop :=
  ∃ bases batches, orderBases input.baseOrder input.bases = some bases ∧
    expectedRecords input = .ok batches ∧
    Utf8.read limits wire = .ok ⟨input.fields, bases, batches, .eos (wire.len - 8)⟩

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
      match checked : Utf8.read limits bytes with
      | .error cause => throw (.readback cause)
      | .ok trace =>
        let expected : Trace := ⟨input.fields, bases, batches, .eos (bytes.len - 8)⟩
        if exact : trace = expected then
          return ⟨bytes, bases, batches, ordered, expanded, checked.trans (congrArg Except.ok exact)⟩
        else throw .readbackMismatch

end Internal

/-- Emit the mixed schema, the ordered full bases, the ordered records, and
EOS. Return bytes after exact recovery by the public mixed Utf8 reader. -/
def emit (limits : Limits) (input : Input) : Except Error KBytes :=
  (Internal.emitChecked limits input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.Writer
