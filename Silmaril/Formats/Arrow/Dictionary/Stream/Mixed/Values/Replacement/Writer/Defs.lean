module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Writer.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Replacement.Writer.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Writer

open Values.Writer (FieldInput observeBase)
open Signed.Writer (RecordColumn)
open Arrow.Writer (ColumnValues)
open Values.Delta.Writer (original supplied)

inductive Step where
  | dictionary (id : Int) (update : Update) (values : ColumnValues)
  | record (columns : List RecordColumn)

def Step.isReplacement : Step → Bool
  | .dictionary _ .replace _ => true
  | _ => false

/-- Bases are supplied with fields in schema order. The base order is a
permutation of their IDs. The writer emits every step in caller order. -/
structure Input where
  columns : List FieldInput
  baseOrder : List Int
  steps : List Step

def Input.fields (input : Input) : List MixedValueField := input.columns.map FieldInput.field

def Input.bases (input : Input) : List (Int × ColumnValues) := Values.Writer.basesOf input.columns

def Input.advertised (input : Input) : Bool := input.steps.any Step.isReplacement

inductive Error where
  | baseOrRecord (cause : Values.Writer.Error)
  | baseDecodeLimit
  | update (ordinal : Nat) (cause : Many.Replacement.Error)
  | updateType (ordinal : Nat) (id : Int) (declared supplied : Arrow.FieldType)
  | budget (cause : Many.Writer.Error)
  | binding (cause : Values.Error)
  | readback (cause : Many.OpenError)
  | readbackMismatch
  deriving DecidableEq, Repr

/-- The writer preserves the exact typed updates and original record slots.
The checked reader identifies each record's active generation. -/
inductive Follows : List Step → List Event → Prop
  | nil : Follows [] []
  | dictionary {id update values steps events} (rest : Follows steps events) :
      Follows (.dictionary id update values :: steps)
        (.dictionary id update ⟨values.type, values.observe⟩ :: events)
  | record {columns generations batch steps events} (slots : batch.map original = columns.map supplied)
      (rest : Follows steps events) :
      Follows (.record columns :: steps) (.record generations batch :: events)

namespace Internal

open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Internal (Active bindUpdate rebindWorkFor)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Delta.Internal (activeAt)
open Many.Internal (forWidth baseFrameWork)
open Many.Replacement.Internal (baseCapacity generationExhausted remainingEntries updateWork valueLimitsFor)
open Many.Replacement.Writer.Internal (boundedCountFor schemaExtra schemaFrameWith)
open Many.Writer.Internal (Budget debit orderBases)
open File.Writer.Internal (assembleStream checkBody checkMetadataSize dictionarySizeFor typedDictionaryFrame
  typedDictionaryInput)
open Signed.Writer.Internal (RecordPlan expandBatchWith layoutError prepareRecordList)
open Values.Writer.Internal (Binding baseFrames expandColumn fragment prepareBases schemaFrame schemaPayloadSize)

structure Cursor (fields : List MixedValueField) where
  active : Active fields
  budget : Budget
  updates : Nat
  ordinal : Nat

inductive FramePlan where
  | dictionary (id : Int) (update : Update) (values : ColumnValues)
  | record (plan : RecordPlan)

def mapBaseError (limits : Limits) (cause : Values.Writer.Error) : Error :=
  match cause with
  | .shape (.shape (.encoding .entryLimit)) =>
    if limits.decodedEntries < limits.many.stream.entries then .baseDecodeLimit else .baseOrRecord cause
  | _ => .baseOrRecord cause

def prepare (limits : Limits) (input : Input) :
    Except Error (List (Int × ColumnValues) × Cursor input.fields) := do
  let cap := baseCapacity limits
  let (budget, _) ← (prepareBases { limits.many with stream.entries := cap }
    ⟨input.columns, input.baseOrder, []⟩).mapError (mapBaseError limits)
  let some ordered := orderBases input.baseOrder input.bases | throw (.budget .baseOrder)
  let snapshot := initial input.fields (ordered.map observeBase)
  let bindings ← (Values.Internal.bindFields snapshot.bases input.fields).mapError .binding
  let used := cap - budget.entries
  return (ordered, ⟨⟨snapshot, bindings, limits.decodedEntries - used⟩,
    { budget with entries := limits.many.stream.entries - used }, limits.updates, ordered.length⟩)

def checkUpdate (limits : Limits) {fields : List MixedValueField} (before : Cursor fields)
    (id : Int) (update : Update) (values : ColumnValues) : Except Error (Cursor fields) := do
  let refuse := Error.update before.ordinal
  let some found := activeAt id before.active.bindings.val | throw (refuse (.stream (.unknownId id)))
  let active := found.val
  if active.kind != values.type then throw (.updateType before.ordinal id active.kind values.type)
  if generationExhausted (update == .append) (before.active.snapshot.generation id) limits.generations then
    throw (refuse (.generationLimit id))
  let width := fields.length
  let budget := before.budget
  if baseFrameWork width > budget.work then throw (refuse (.stream .workLimit))
  if before.updates = 0 then throw (refuse .updateLimit)
  let narrow := forWidth limits.many width
  let current := active.cells.size
  let retained := update.retained current
  let valueCap := valueLimitsFor narrow budget.entries current
  let available := budget.work - baseFrameWork width
  let cap := min narrow.ipc.rows
    (min (valueCap.stream.entries - retained) (min before.active.decoded (available - current)))
  let count := match values with
    | .int32 cells => boundedCountFor cells cap
    | .utf8 cells => boundedCountFor cells cap
  if count > narrow.ipc.rows then throw (.budget (.encoding (.wire (.limit .rows))))
  let reserve := rebindWorkFor narrow budget.entries update current count
  if reserve > available then throw (refuse (.stream .workLimit))
  (Stream.Replacement.Internal.checkValueBudget valueCap retained current before.active.decoded
    (available - reserve) count).mapError (refuse ∘ .values id)
  let batch := typedDictionaryInput values
  let metadata := dictionarySizeFor values.type
  (checkMetadataSize narrow.ipc metadata).mapError (.budget ∘ .encoding)
  (checkBody narrow batch).mapError (.budget ∘ .encoding)
  let wire ← (debit .wireLimit budget.wire (8 + metadata + batch.bodySize)).mapError .budget
  let next ← (bindUpdate before.active id update ⟨values.type, values.observe⟩ count).mapError .binding
  let work := budget.work - (updateWork width current count + reserve)
  return ⟨next.val, { budget with wire, work, entries := remainingEntries update budget.entries current count },
    before.updates - 1, before.ordinal + 1⟩

def checkStep (limits : Limits) {fields : List MixedValueField} (before : Cursor fields) :
    Step → Except Error ((Event × FramePlan) × Cursor fields)
  | .dictionary id update values => do
    let after ← checkUpdate limits before id update values
    return ((.dictionary id update ⟨values.type, values.observe⟩, .dictionary id update values), after)
  | .record columns => do
    let ([plan], budget) ← (prepareRecordList limits.many (fields.map physical)
      [columns] before.ordinal before.budget).mapError (.baseOrRecord ∘ .shape)
      | throw (.baseOrRecord (.shape layoutError))
    let batch ← (expandBatchWith (expandColumn before.ordinal) (.shape layoutError) 0
      (before.active.bindings.val.map Binding.ofReader) columns).mapError .baseOrRecord
    return ((.record before.active.snapshot.generations batch, .record plan),
      { before with budget, ordinal := before.ordinal + 1 })

/-- Preflight all steps before packing any frame. The last budget retains
the remaining wire capacity for a possible Schema feature declaration. -/
def checkSteps (limits : Limits) {fields : List MixedValueField} :
    Cursor fields → List Step → Except Error (List (Event × FramePlan) × Budget)
  | before, [] => .ok ([], before.budget)
  | before, step :: rest => do
    let (prepared, next) ← checkStep limits before step
    let (tail, budget) ← checkSteps limits next rest
    return (prepared :: tail, budget)

def reserveFeature (limits : Many.Limits) (fields : List MixedValueField) (advertised : Bool)
    (budget : Budget) : Except Error Unit := do
  if advertised then
    (checkMetadataSize limits.stream.ipc (48 + schemaPayloadSize fields + schemaExtra)).mapError (.budget ∘ .encoding)
    let _ ← (debit .wireLimit budget.wire schemaExtra).mapError .budget

def encodeStep (limits : Stream.Limits) : FramePlan → Except Error FileWriter.RecordFrame
  | .dictionary id update values =>
    (typedDictionaryFrame limits id (update == .append) values).mapError (.budget ∘ .encoding)
  | .record plan => (Signed.Writer.Internal.emitRecord limits.ipc plan).mapError (.baseOrRecord ∘ .shape)

def assemble (limits : Many.Limits) (fields : List MixedValueField) (advertised : Bool)
    (ordered : List (Int × ColumnValues)) (plans : List FramePlan) : Except Error KBytes := do
  let first :: later ← (baseFrames limits fields.length ordered).mapError .budget
    | throw (.budget .emptySchema)
  let frames ← plans.mapM (encodeStep (forWidth limits fields.length))
  let schema := if advertised then schemaFrameWith (fields.map fragment) else schemaFrame fields
  return assembleStream schema first (later ++ frames)

def Readback (limits : Limits) (input : Input) (wire : KBytes) : Prop :=
  ∃ ordered cursor checked budget,
    prepare limits input = .ok (ordered, cursor) ∧
    checkSteps limits cursor input.steps = .ok (checked, budget) ∧
    Replacement.read limits wire =
      .ok ⟨input.advertised, input.fields, ordered.map observeBase, checked.map Prod.fst, .eos (wire.len - 8)⟩

def emitChecked (limits : Limits) (input : Input) : Except Error {wire : KBytes // Readback limits input wire} :=
  match prepared : prepare limits input with
  | .error cause => .error cause
  | .ok (ordered, cursor) =>
    match validated : checkSteps limits cursor input.steps with
    | .error cause => .error cause
    | .ok (checked, budget) => do
      reserveFeature limits.many input.fields input.advertised budget
      let bytes ← assemble limits.many input.fields input.advertised ordered (checked.map Prod.snd)
      match read : Replacement.read limits bytes with
      | .error cause => throw (.readback cause)
      | .ok trace =>
        let expected : Trace :=
          ⟨input.advertised, input.fields, ordered.map observeBase, checked.map Prod.fst, .eos (bytes.len - 8)⟩
        if exact : trace = expected then
          return ⟨bytes, ordered, cursor, checked, budget, prepared, validated, read.trans (congrArg Except.ok exact)⟩
        else throw .readbackMismatch

end Internal

/-- Emit full typed bases, then caller-ordered records and updates.
DICTIONARY_REPLACEMENT is advertised precisely when a step replaces a dictionary. -/
def emit (limits : Limits) (input : Input) : Except Error KBytes :=
  (Internal.emitChecked limits input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Replacement.Writer
