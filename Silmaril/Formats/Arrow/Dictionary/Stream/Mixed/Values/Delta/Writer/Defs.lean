module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer

open Values.Writer (FieldInput observeBase)
open Signed.Writer (RecordColumn)
open Arrow.Writer (ColumnValues)

inductive Step where
  | append (id : Int) (values : ColumnValues)
  | record (columns : List RecordColumn)

/-- The columns supply the schema and full typed bases. After emitting the
bases in the specified permutation, the writer visits each step in order. -/
structure Input where
  columns : List FieldInput
  baseOrder : List Int
  steps : List Step

def Input.fields (input : Input) : List MixedValueField := input.columns.map FieldInput.field

def Input.bases (input : Input) : List (Int × ColumnValues) := Values.Writer.basesOf input.columns

inductive Error where
  | baseOrRecord (cause : Values.Writer.Error)
  | unknownId (ordinal : Nat) (id : Int)
  | deltaType (ordinal : Nat) (id : Int) (declared supplied : Arrow.FieldType)
  | deltaLimit (ordinal : Nat)
  | budget (cause : Many.Writer.Error)
  | binding (cause : Values.Error)
  | readback (cause : Many.OpenError)
  | readbackMismatch
  deriving DecidableEq, Repr

/-- The raw slots of a record retain both the plain values and optional
dictionary indices, including a live index into a null dictionary cell. -/
def original : ObservedColumn → Sum Column Signed.Indices
  | .plain cells => .inl cells
  | .dictionary indices _ => .inr indices

def supplied : RecordColumn → Sum Column Signed.Indices
  | .utf8 cells => .inl (ColumnValues.utf8 cells).observe
  | .int32 cells => .inl (ColumnValues.int32 cells).observe
  | .indices indices => .inr indices

inductive Follows : List Step → List Event → Prop
  | nil : Follows [] []
  | append {id values steps events} (rest : Follows steps events) :
      Follows (.append id values :: steps) (.append id ⟨values.type, values.observe⟩ :: events)
  | record {columns batch steps events} (slots : batch.map original = columns.map supplied)
      (rest : Follows steps events) :
      Follows (.record columns :: steps) (.record batch :: events)

namespace Internal

open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Internal (Active activeAt bindAppend rebindWorkFor)
open Many.Delta.Internal (appendWork)
open Many.Internal (forWidth)
open Many.Writer.Internal (Budget debit orderBases)
open File.Writer.Internal (assembleStream checkBody checkMetadataSize dictionarySizeFor typedDictionaryFrame
  typedDictionaryInput)
open Signed.Writer.Internal (RecordPlan expandBatchWith layoutError prepareRecordList)
open Values.Writer.Internal (baseFrames expandColumn prepareBases schemaFrame)

structure Cursor (fields : List MixedValueField) where
  active : Active fields
  budget : Budget
  deltas : Nat
  ordinal : Nat

inductive FramePlan where
  | append (id : Int) (values : ColumnValues)
  | record (plan : RecordPlan)

def prepare (limits : Limits) (input : Input) :
    Except Error (List (Int × ColumnValues) × Cursor input.fields) := do
  let (budget, _) ← (prepareBases limits.many ⟨input.columns, input.baseOrder, []⟩).mapError .baseOrRecord
  let some ordered := orderBases input.baseOrder input.bases
    | throw (.budget .baseOrder)
  let bases := ordered.map observeBase
  let bindings ← (Values.Internal.bindFields bases input.fields).mapError .binding
  return (ordered, ⟨⟨bases, bindings⟩, budget, limits.deltas, ordered.length⟩)

def checkAppend (limits : Many.Limits) {fields : List MixedValueField} (cursor : Cursor fields)
    (id : Int) (values : ColumnValues) : Except Error (Cursor fields) := do
  let some found := activeAt id cursor.active.bindings.val | throw (.unknownId cursor.ordinal id)
  let active := found.val
  if active.kind != values.type then throw (.deltaType cursor.ordinal id active.kind values.type)
  if cursor.deltas = 0 then throw (.deltaLimit cursor.ordinal)
  let exceeds := match values with
    | .int32 cells => !(cells.drop cursor.budget.entries).isEmpty
    | .utf8 cells => !(cells.drop cursor.budget.entries).isEmpty
  if exceeds then throw (.budget (.encoding .entryLimit))
  let width := fields.length
  let batch := typedDictionaryInput values
  let added := batch.rowCount
  let work ← (debit .workLimit cursor.budget.work (appendWork width active.cells.size added +
    rebindWorkFor width (limits.stream.entries - cursor.budget.entries) added)).mapError .budget
  let metadataBytes := dictionarySizeFor values.type
  (checkMetadataSize limits.stream.ipc metadataBytes).mapError (.budget ∘ .encoding)
  (checkBody (forWidth limits width) batch).mapError (.budget ∘ .encoding)
  let wire ← (debit .wireLimit cursor.budget.wire (8 + metadataBytes + batch.bodySize)).mapError .budget
  let next ← (bindAppend cursor.active id ⟨values.type, values.observe⟩).mapError .binding
  return { cursor with
    active := next.val
    budget := { cursor.budget with wire, work, entries := cursor.budget.entries - added }
    deltas := cursor.deltas - 1
    ordinal := cursor.ordinal + 1 }

def recordBinding {bases : Bases} : Values.Internal.Binding bases → Values.Writer.Internal.Binding :=
  Values.Writer.Internal.Binding.ofReader

def checkStep (limits : Many.Limits) {fields : List MixedValueField} (cursor : Cursor fields) :
    Step → Except Error ((Event × FramePlan) × Cursor fields)
  | .append id values => do
    let next ← checkAppend limits cursor id values
    return ((.append id ⟨values.type, values.observe⟩, .append id values), next)
  | .record columns => do
    let ([plan], budget) ← (prepareRecordList limits (fields.map physical)
      [columns] cursor.ordinal cursor.budget).mapError (.baseOrRecord ∘ .shape)
      | throw (.baseOrRecord (.shape layoutError))
    let batch ← (expandBatchWith (expandColumn cursor.ordinal) (.shape layoutError) 0
      (cursor.active.bindings.val.map recordBinding) columns).mapError .baseOrRecord
    return ((.record batch, .record plan), { cursor with budget, ordinal := cursor.ordinal + 1 })

/-- Preflight every step before packing any frame. Return the budget
left after the structural checks for encoders that also reserve codec work. -/
def checkStepsWithBudget (limits : Many.Limits) {fields : List MixedValueField} :
    Cursor fields → List Step → Except Error (List (Event × FramePlan) × Budget)
  | cursor, [] => .ok ([], cursor.budget)
  | cursor, step :: rest => do
    let (prepared, next) ← checkStep limits cursor step
    let (tail, budget) ← checkStepsWithBudget limits next rest
    return (prepared :: tail, budget)

def checkSteps (limits : Many.Limits) {fields : List MixedValueField} (cursor : Cursor fields)
    (steps : List Step) : Except Error (List (Event × FramePlan)) :=
  (checkStepsWithBudget limits cursor steps).map Prod.fst

def encodeStep (limits : Stream.Limits) : FramePlan → Except Error FileWriter.RecordFrame
  | .append id values => (typedDictionaryFrame limits id true values).mapError (.budget ∘ .encoding)
  | .record plan => (Signed.Writer.Internal.emitRecord limits.ipc plan).mapError (.baseOrRecord ∘ .shape)

def assemble (limits : Many.Limits) (fields : List MixedValueField) (ordered : List (Int × ColumnValues))
    (plans : List FramePlan) : Except Error KBytes := do
  let first :: later ← (baseFrames limits fields.length ordered).mapError .budget
    | throw (.budget .emptySchema)
  let frames ← plans.mapM (encodeStep (forWidth limits fields.length))
  return assembleStream (schemaFrame fields) first (later ++ frames)

def Readback (limits : Limits) (input : Input) (wire : KBytes) : Prop :=
  ∃ ordered cursor checked,
    prepare limits input = .ok (ordered, cursor) ∧
    checkSteps limits.many cursor input.steps = .ok checked ∧
    Delta.read limits wire =
      .ok ⟨input.fields, ordered.map observeBase, checked.map Prod.fst, .eos (wire.len - 8)⟩

def emitChecked (limits : Limits) (input : Input) : Except Error {wire : KBytes // Readback limits input wire} :=
  match prepared : prepare limits input with
  | .error cause => .error cause
  | .ok (ordered, cursor) =>
    match validated : checkSteps limits.many cursor input.steps with
    | .error cause => .error cause
    | .ok checked => do
      let bytes ← assemble limits.many input.fields ordered (checked.map Prod.snd)
      match read : Delta.read limits bytes with
      | .error cause => throw (.readback cause)
      | .ok trace =>
        let expected : Trace := ⟨input.fields, ordered.map observeBase, checked.map Prod.fst, .eos (bytes.len - 8)⟩
        if exact : trace = expected then
          return ⟨bytes, ordered, cursor, checked, prepared, validated, read.trans (congrArg Except.ok exact)⟩
        else throw .readbackMismatch

end Internal

/-- Write a checked stream of typed bases and caller-ordered append and
record steps. Indices are validated against the active base at their frame. -/
def emit (limits : Limits) (input : Input) : Except Error KBytes :=
  (Internal.emitChecked limits input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer
