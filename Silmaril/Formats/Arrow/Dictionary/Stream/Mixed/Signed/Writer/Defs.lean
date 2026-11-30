module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Writer.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer

inductive FieldInput where
  | plain (field : Arrow.Field)
  | dictionary (field : Field) (width : IndexWidth) (base : DictionaryValues)

def FieldInput.field : FieldInput → SignedMixedField
  | .plain field => .plain field
  | .dictionary field width _ => .dictionary field width

def FieldInput.base? : FieldInput → Option (Field × DictionaryValues)
  | .plain _ => none
  | .dictionary field _ base => some (field, base)

inductive RecordColumn where
  | int32 (values : List (Option Int32))
  | utf8 (values : List (Option String))
  | indices (values : Indices)

def RecordColumn.length : RecordColumn → Nat
  | .int32 values => values.length
  | .utf8 values => values.length
  | .indices values => values.length

def RecordColumn.exceeds (rows : Nat) : RecordColumn → Bool
  | .int32 values => !(values.drop rows).isEmpty
  | .utf8 values => !(values.drop rows).isEmpty
  | .indices values => !(values.drop rows).isEmpty

/-- Report the original signed indices in their field positions, with none
at ordinary value columns. An inner none denotes a null index slot. -/
def RecordColumn.indices? : RecordColumn → Option Indices
  | .indices values => some values
  | _ => none

def ObservedColumn.indices? : Signed.ObservedColumn → Option Indices
  | .plain _ => none
  | .dictionary batch => some batch.indices

/-- Supply fields and records in schema order. Each dictionary supplies its
full base. The base frame order is an explicit permutation of schema IDs. -/
structure Input where
  columns : List FieldInput
  baseOrder : List Int
  records : List (List RecordColumn)

def Input.fields (input : Input) : List SignedMixedField :=
  input.columns.map FieldInput.field

def Input.bases (input : Input) : Many.Bases :=
  (input.columns.filterMap FieldInput.base?).map fun (field, base) => (field.id, base)

inductive Error where
  | shape (cause : Many.Writer.Error)
  | schemaKinds
  | columnKind (ordinal column : Nat)
  | indexWidth (ordinal column : Nat) (id : Int) (row : Nat) (width : IndexWidth) (index : Int)
  | index (ordinal column : Nat) (id : Int) (cause : IndexError)
  | readback (cause : Many.OpenError)
  | readbackMismatch
  deriving DecidableEq, Repr

def Representable (width : IndexWidth) (index : Int) : Prop :=
  -Int.ofNat (signBit width) ≤ index ∧ index < Int.ofNat (signBit width)

instance (width : IndexWidth) (index : Int) : Decidable (Representable width index) := by
  unfold Representable
  infer_instance

/-- Form the complete nonnegative wire word after checking the signed range. -/
def indexWord (width : IndexWidth) (index : Int) : Nat :=
  (if index < 0 then index + Int.ofNat (2 * signBit width) else index).toNat

def referenceColumn : FieldInput → RecordColumn → Option Signed.ObservedColumn
  | .plain ⟨_, _, .int32⟩, .int32 values => some (.plain (values.map (Option.map Value.int32)))
  | .plain ⟨_, _, .utf8⟩, .utf8 values => some (.plain (values.map (Option.map Value.utf8)))
  | .dictionary _ _ base, .indices indices =>
    (Signed.referenceExpand base indices).map fun values => .dictionary ⟨indices, values⟩
  | _, _ => none

def referenceBatchWith {α β : Type} (reference : α → RecordColumn → Option β) :
    List α → List RecordColumn → Option (List β)
  | [], [] => some []
  | field :: fields, column :: columns => do
    return (← reference field column) :: (← referenceBatchWith reference fields columns)
  | _, _ => none

def referenceBatch := referenceBatchWith referenceColumn

def reference (input : Input) : Option (List Batch) :=
  input.records.mapM (referenceBatch input.columns)

namespace Internal

open File.Writer.Internal (assembleStream checkMetadataSize fieldFragmentWith frame)
open Many.Writer.Internal (Budget baseFrames checkBaseBodies checkSchema debit orderBases
  schemaPayloadSizeWith schemaPayloadWith)
open Many.Internal (recordFrameWork)
open MetadataWriter.Wire (batchSize messagePrefix)

def layoutError : Error := .shape (.encoding (.wire (.malformed .batchLayout)))

def fieldSize : SignedMixedField → Nat
  | .plain field => Mixed.Writer.Internal.flatFragmentSize (.plain field)
  | .dictionary field _ => File.Writer.Internal.fieldSize field

def fragment : SignedMixedField → Nat × KBytes
  | .plain field => Mixed.Writer.Internal.flatFragment (.plain field)
  | .dictionary field width => (16, fieldFragmentWith field (8 * width.bytes))

def schemaPayload (fields : List SignedMixedField) : KBytes :=
  schemaPayloadWith (fields.map fragment)

def schemaPayloadSize (fields : List SignedMixedField) : Nat :=
  schemaPayloadSizeWith (fields.map fieldSize)

def schemaFrameWith (payload : KBytes) : KBytes :=
  frame (messagePrefix 1 56 0 ++ payload) KBytes.empty

def schemaFrame (fields : List SignedMixedField) : KBytes :=
  schemaFrameWith (schemaPayload fields)

inductive PhysicalColumn where
  | plain (values : Arrow.Writer.ColumnValues)
  | indices (width : IndexWidth) (values : Indices)

def PhysicalColumn.node : PhysicalColumn → FieldNode
  | .plain values => ⟨values.length, values.nullCount⟩
  | .indices _ values => ⟨values.length, values.countP Option.isNone⟩

def PhysicalColumn.bufferSizes : PhysicalColumn → List Nat
  | .plain values => values.bufferSizes
  | .indices width values => [(values.length + 7) / 8, width.bytes * values.length]

def PhysicalColumn.emit : PhysicalColumn → List KBytes
  | .plain values => values.emit
  | .indices width values =>
    [Arrow.Writer.emitBitmap values, Arrow.Writer.emitWords width.bytes
      (values.map fun index => indexWord width (index.getD 0))]

def prepareColumn (ordinal column rows : Nat) (field : SignedMixedField) (values : RecordColumn) :
    Except Error PhysicalColumn := do
  if values.exceeds rows then throw layoutError
  let physical ← match field, values with
    | .plain ⟨_, _, .int32⟩, .int32 values => pure (.plain (.int32 values))
    | .plain ⟨_, _, .utf8⟩, .utf8 values =>
      if (Arrow.Writer.ColumnValues.utf8 values).OffsetFits then pure (.plain (.utf8 values))
      else throw (.shape (.encoding (.wire (.malformed .stringOffsets))))
    | .dictionary _ width, .indices indices => pure (.indices width indices)
    | _, _ => throw (.columnKind ordinal column)
  if physical.node.Fits rows (layoutField field) then return physical else throw layoutError

structure RecordPlan where
  rows : Nat
  columns : List PhysicalColumn

def RecordPlan.bodySize (plan : RecordPlan) : Nat :=
  (plan.columns.flatMap PhysicalColumn.bufferSizes).foldl
    (fun total size => total + size + Arrow.Writer.padding size) 0

def prepareRecord (limits : Limits) (fields : List SignedMixedField) (metadataBytes perRow ordinal : Nat)
    (columns : List RecordColumn) (budget : Budget) : Except Error (RecordPlan × Budget) := do
  let width := fields.length
  if budget.records = 0 then throw (.shape (.encoding (.wire (.limit .batches))))
  if !(columns.drop width).isEmpty || columns.length ≠ width then throw layoutError
  if columns.head?.any (RecordColumn.exceeds budget.rows) then
    throw (.shape (.encoding (.wire (.limit .totalRows))))
  if columns.head?.any (RecordColumn.exceeds limits.stream.ipc.rows) then
    throw (.shape (.encoding (.wire (.limit .rows))))
  let rows := (columns.head?.map RecordColumn.length).getD 0
  let work ← (debit .workLimit budget.work (recordFrameWork width + perRow * rows)).mapError .shape
  if rows ≥ 2^63 then throw layoutError
  let physical ← ((fields.zip columns).zipIdx).mapM fun ((field, values), column) =>
    prepareColumn ordinal column rows field values
  let plan := ⟨rows, physical⟩
  let bytes := plan.bodySize
  if bytes > limits.stream.ipc.bodyBytes then throw (.shape (.encoding (.wire (.limit .bodyBytes))))
  if bytes ≥ 2^63 then throw layoutError
  let wire ← (debit .wireLimit budget.wire (8 + metadataBytes + bytes)).mapError .shape
  return (plan, { budget with wire, work, rows := budget.rows - rows, records := budget.records - 1 })

/-- Reserve the common schema, full bases and binding allowances. The
framing profile supplies the remaining structural work for its container. -/
def prepareBases (limits : Limits) (columns : List FieldInput) (reserveWork : Nat → Nat → Nat) :
    Except Error (Budget × Nat) := do
  if !(columns.drop limits.stream.ipc.fields).isEmpty then
    throw (.shape (.encoding (.wire (.limit .fields))))
  let fields := columns.map FieldInput.field
  let width := fields.length
  let dictionaries := columns.filterMap FieldInput.base?
  if dictionaries.isEmpty || dictionaries.length = width then throw .schemaKinds
  let schemaBytes := 48 + schemaPayloadSize fields
  let initial ← (checkSchema limits width (dictionaries.map Prod.fst) schemaBytes).mapError .shape
  (checkBaseBodies limits width dictionaries initial (reserveWork width dictionaries.length)).mapError .shape

def prepareRecordList (limits : Limits) (fields : List SignedMixedField)
    (records : List (List RecordColumn)) (ordinal : Nat) (initial : Budget) :
    Except Error (List RecordPlan × Budget) := do
  if !(records.drop initial.records).isEmpty then throw (.shape (.encoding (.wire (.limit .batches))))
  let width := fields.length
  let metadataBytes := batchSize width (fields.map arity).sum
  if !records.isEmpty then
    (checkMetadataSize limits.stream.ipc metadataBytes).mapError (.shape ∘ .encoding)
  let perRow := rowWork fields
  let mut budget := initial
  let mut plans := []
  for (columns, ordinal) in records.zipIdx ordinal do
    let (plan, next) ← prepareRecord limits fields metadataBytes perRow ordinal columns budget
    plans := plan :: plans
    budget := next
  return (plans.reverse, budget)

def prepareRecords (limits : Limits) (input : Input) : Except Error (List RecordPlan) := do
  let (initial, _) ← prepareBases limits input.columns (fun width _ => recordFrameWork width)
  let (plans, _) ← prepareRecordList limits input.fields input.records input.bases.length initial
  return plans

inductive Binding where
  | plain (kind : FieldType)
  | dictionary (id : Int) (width : IndexWidth) (base : Array (Option String))

def FieldInput.binding : FieldInput → Binding
  | .plain field => .plain field.type
  | .dictionary field width base => .dictionary field.id width base.toArray

def checkRepresentableWith {ε : Type} (fits : Int → Prop) [DecidablePred fits]
    (refuse : Nat → Int → ε) (indices : Indices) : Except ε Unit := do
  for (value, row) in indices.zipIdx do
    if let some index := value then
      if ¬ fits index then throw (refuse row index)

def checkRepresentable (ordinal column : Nat) (id : Int) (width : IndexWidth) (indices : Indices) :
    Except Error Unit :=
  checkRepresentableWith (Representable width) (fun row => .indexWidth ordinal column id row width) indices

def expandColumnWith {ε : Type} (check : Int → IndexWidth → Indices → Except ε Unit)
    (refuseIndex : Int → IndexError → ε) (refuseKind : ε) :
    Binding → RecordColumn → Except ε Signed.ObservedColumn
  | .plain .int32, .int32 values => .ok (.plain (values.map (Option.map Value.int32)))
  | .plain .utf8, .utf8 values => .ok (.plain (values.map (Option.map Value.utf8)))
  | .dictionary id width base, .indices indices => do
    check id width indices
    let values ← (Signed.expandFrom base 0 indices).mapError (refuseIndex id)
    return .dictionary ⟨indices, values⟩
  | _, _ => .error refuseKind

def expandColumn (ordinal column : Nat) : Binding → RecordColumn → Except Error Signed.ObservedColumn :=
  expandColumnWith (checkRepresentable ordinal column) (.index ordinal column) (.columnKind ordinal column)

def expandBatchWith {α β ε : Type} (expand : Nat → α → RecordColumn → Except ε β)
    (refuseLayout : ε) : Nat → List α → List RecordColumn → Except ε (List β)
  | _, [], [] => .ok []
  | column, binding :: bindings, values :: columns => do
    return (← expand column binding values) ::
      (← expandBatchWith expand refuseLayout (column + 1) bindings columns)
  | _, _, _ => .error refuseLayout

def expandBatch (ordinal : Nat) : Nat → List Binding → List RecordColumn → Except Error Batch :=
  expandBatchWith (expandColumn ordinal) layoutError

def expandRecordsWith {α β ε : Type}
    (expand : Nat → Nat → α → RecordColumn → Except ε β) (refuseLayout : ε)
    (bindings : List α) (records : List (List RecordColumn)) (first : Nat) : Except ε (List (List β)) :=
  (records.zipIdx first).mapM fun (record, ordinal) =>
    expandBatchWith (expand ordinal) refuseLayout 0 bindings record

def expandRecords (columns : List FieldInput) (records : List (List RecordColumn)) (first : Nat) :
    Except Error (List Batch) :=
  expandRecordsWith expandColumn layoutError (columns.map FieldInput.binding) records first

def expectedRecords (input : Input) : Except Error (List Batch) :=
  expandRecords input.columns input.records input.baseOrder.length

def emitRecord (ipc : Arrow.Limits) (plan : RecordPlan) : Except Error FileWriter.RecordFrame := do
  let (descriptors, body) := Arrow.Writer.packBuffers 0 (plan.columns.flatMap PhysicalColumn.emit)
  let metadata := ⟨plan.rows, plan.columns.map PhysicalColumn.node, descriptors⟩
  let message : Message := ⟨.recordBatch metadata, body.len⟩
  let bytes ← (StreamWriter.emitFrame ipc message body).mapError (.shape ∘ .encoding ∘ .wire)
  return ⟨bytes, 8 + MetadataWriter.wireSize message, body.len⟩

def assembleFrames {α : Type} (limits : Limits) (fields : List α) (schema : List α → KBytes)
    (bases : Except Many.Writer.Error (List FileWriter.RecordFrame)) (plans : List RecordPlan) :
    Except Error KBytes := do
  let first :: later ← bases.mapError .shape | throw .schemaKinds
  let records ← plans.mapM (emitRecord (Many.Internal.forWidth limits fields.length).ipc)
  return assembleStream (schema fields) first (later ++ records)

def assembleWith {α : Type} (limits : Limits) (fields : List α) (schema : List α → KBytes) (ordered : Many.Bases)
    (plans : List RecordPlan) : Except Error KBytes :=
  assembleFrames limits fields schema (baseFrames limits fields.length ordered) plans

def assemble (limits : Limits) (fields : List SignedMixedField) (ordered : Many.Bases)
    (plans : List RecordPlan) : Except Error KBytes :=
  assembleWith limits fields schemaFrame ordered plans

def Readback (limits : Limits) (input : Input) (wire : KBytes) : Prop :=
  ∃ bases batches, orderBases input.baseOrder input.bases = some bases ∧
    expectedRecords input = .ok batches ∧
    Signed.read limits wire = .ok ⟨input.fields, bases, batches, .eos (wire.len - 8)⟩

def emitChecked (limits : Limits) (input : Input) : Except Error {wire : KBytes // Readback limits input wire} := do
  let plans ← prepareRecords limits input
  match ordered : orderBases input.baseOrder input.bases with
  | none => throw (.shape .baseOrder)
  | some bases =>
    match expanded : expectedRecords input with
    | .error cause => throw cause
    | .ok batches =>
      let bytes ← assemble limits input.fields bases plans
      match checked : Signed.read limits bytes with
      | .error cause => throw (.readback cause)
      | .ok trace =>
        let expected : Trace := ⟨input.fields, bases, batches, .eos (bytes.len - 8)⟩
        if exact : trace = expected then
          return ⟨bytes, bases, batches, ordered, expanded, checked.trans (congrArg Except.ok exact)⟩
        else throw .readbackMismatch

end Internal

/-- Serialize the mixed schema, ordered full bases and records through
modern EOS. Return bytes after exact readback by the signed-width reader. -/
def emit (limits : Limits) (input : Input) : Except Error KBytes :=
  (Internal.emitChecked limits input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer
