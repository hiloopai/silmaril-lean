module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.Writer

inductive Step where
  | append (id : Int) (values : DictionaryValues)
  | record (indices : Many.Writer.RecordIndices)
  deriving DecidableEq, Repr

/-- Field and base pairs follow schema order. The base order supplies a
permutation of their IDs. Steps run after all bases. -/
structure Input where
  columns : List (Field × DictionaryValues)
  baseOrder : List Int
  steps : List Step

def Input.baseInput (input : Input) : Many.Writer.Input :=
  ⟨input.columns, input.baseOrder, []⟩

inductive Error where
  | baseOrRecord (cause : Many.Writer.Error)
  | unknownId (ordinal : Nat) (id : Int)
  | deltaLimit (ordinal : Nat)
  | readback (cause : Many.OpenError)
  | readbackMismatch
  deriving DecidableEq, Repr

/-- Each event retains its input append or the original index columns of its
input record. The reader's reference replay supplies the expanded values. -/
inductive Follows : List Step → List Event → Prop
  | nil : Follows [] []
  | append {id entries steps events} (rest : Follows steps events) :
      Follows (.append id entries :: steps) (.append id entries :: events)
  | record {indices batch steps events} (exactIndices : batch.map (·.indices) = indices)
      (rest : Follows steps events) :
      Follows (.record indices :: steps) (.record batch :: events)

namespace Internal

open Many.Writer.Internal (Budget baseFrames checkBases checkRecord debit expandBatch
  orderBases recordInput recordLimits schemaFrame)
open File.Writer.Internal (assembleStream checkBody dictionaryFrame dictionaryInput dictionarySize)
open Many.Delta.Internal (appendBinding appendWork lookupBinding)

structure Cursor where
  bindings : Many.Internal.Bindings
  budget : Budget
  deltas : Nat
  ordinal : Nat

def prepare (limits : Limits) (input : Input) : Except Error (Bases × Cursor) := do
  let base := input.baseInput
  let budget ← (checkBases limits.many base).mapError .baseOrRecord
  let some ordered := orderBases input.baseOrder base.bases | throw (.baseOrRecord .baseOrder)
  let bindings := input.columns.map fun (field, values) => (field, values.toArray)
  return (ordered, ⟨bindings, budget, limits.deltas, input.columns.length⟩)

def checkAppend (limits : Many.Limits) (width : Nat) (cursor : Cursor) (id : Int)
    (entries : DictionaryValues) : Except Error Cursor := do
  let some active := lookupBinding id cursor.bindings | throw (.unknownId cursor.ordinal id)
  if cursor.deltas = 0 then throw (.deltaLimit cursor.ordinal)
  if !(entries.drop cursor.budget.entries).isEmpty then throw (.baseOrRecord (.encoding .entryLimit))
  let batch := dictionaryInput entries
  let work ← (debit .workLimit cursor.budget.work (appendWork width active.size batch.rowCount)).mapError
    .baseOrRecord
  (checkBody (Many.Internal.forWidth limits width) batch).mapError (.baseOrRecord ∘ .encoding)
  let wire ← (debit .wireLimit cursor.budget.wire (8 + dictionarySize + batch.bodySize)).mapError .baseOrRecord
  return { cursor with
    bindings := appendBinding id entries cursor.bindings
    budget := { cursor.budget with wire, work, entries := cursor.budget.entries - batch.rowCount }
    deltas := cursor.deltas - 1
    ordinal := cursor.ordinal + 1 }

def checkStep (limits : Many.Limits) (fields : List Field) (cursor : Cursor) :
    Step → Except Error (Event × Cursor)
  | .append id entries =>
    (checkAppend limits fields.length cursor id entries).map fun next => (.append id entries, next)
  | .record indices => do
    let budget ← (checkRecord limits fields indices cursor.budget).mapError .baseOrRecord
    let batch ← (expandBatch cursor.ordinal cursor.bindings indices).mapError .baseOrRecord
    return (.record batch, { cursor with budget, ordinal := cursor.ordinal + 1 })

/-- Validate ordered steps before serializing their frames. Indices are
expanded against the bindings active at that point in the stream. -/
def checkSteps (limits : Many.Limits) (fields : List Field) :
    Cursor → List Step → Except Error (List Event)
  | _, [] => .ok []
  | cursor, step :: rest => do
    let (event, next) ← checkStep limits fields cursor step
    let events ← checkSteps limits fields next rest
    return event :: events

def encodeStep (limits : Many.Limits) (fields : List Field) : Step → Except Error FileWriter.RecordFrame
  | .append id entries =>
    (dictionaryFrame (Many.Internal.forWidth limits fields.length) id true entries).mapError
      (.baseOrRecord ∘ .encoding)
  | .record indices =>
    (FileWriter.emitRecord (recordLimits limits fields.length) (fields.map Stream.Internal.indexField)
      (recordInput fields indices)).mapError (.baseOrRecord ∘ .encoding ∘ .wire)

def assemble (limits : Many.Limits) (input : Input) (ordered : Bases) : Except Error KBytes := do
  let fields := input.baseInput.fields
  let first :: later ← (baseFrames limits fields.length ordered).mapError .baseOrRecord
    | throw (.baseOrRecord .emptySchema)
  let frames ← input.steps.mapM (encodeStep limits fields)
  return assembleStream (schemaFrame fields) first (later ++ frames)

def Readback (limits : Limits) (input : Input) (wire : KBytes) : Prop :=
  ∃ ordered cursor events,
    prepare limits input = .ok (ordered, cursor) ∧
    checkSteps limits.many input.baseInput.fields cursor input.steps = .ok events ∧
    Many.Delta.read limits wire =
      .ok ⟨input.baseInput.fields, ordered, events, .eos (wire.len - 8)⟩

def emitChecked (limits : Limits) (input : Input) :
    Except Error {wire : KBytes // Readback limits input wire} :=
  match prepared : prepare limits input with
  | .error cause => .error cause
  | .ok (ordered, cursor) =>
    match validated : checkSteps limits.many input.baseInput.fields cursor input.steps with
    | .error cause => .error cause
    | .ok events => do
      let bytes ← assemble limits.many input ordered
      match checked : Many.Delta.read limits bytes with
      | .error cause => throw (.readback cause)
      | .ok trace =>
        let expected : Trace := ⟨input.baseInput.fields, ordered, events, .eos (bytes.len - 8)⟩
        if exact : trace = expected then
          return ⟨bytes, ordered, cursor, events, prepared, validated, checked.trans (congrArg Except.ok exact)⟩
        else throw .readbackMismatch

end Internal

/-- Write all bases and the explicit append and record steps, with exact
typed readback through the public append-only reader. -/
def emit (limits : Limits) (input : Input) : Except Error KBytes :=
  (Internal.emitChecked limits input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.Writer
