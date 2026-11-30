module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Replacement.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Many.Replacement.Writer

inductive Step where
  | dictionary (id : Int) (update : Update) (values : DictionaryValues)
  | record (indices : Many.Writer.RecordIndices)
  deriving DecidableEq, Repr

/-- Fields and their bases follow schema order. The base order supplies a
permutation of their IDs. Steps run after all bases. -/
structure Input where
  columns : List (Field × DictionaryValues)
  baseOrder : List Int
  steps : List Step

def Input.baseInput (input : Input) : Many.Writer.Input :=
  ⟨input.columns, input.baseOrder, []⟩

inductive Error where
  | baseOrRecord (cause : Many.Writer.Error)
  | baseDecodeLimit
  | update (ordinal : Nat) (cause : Many.Replacement.Error)
  | readback (cause : Many.OpenError)
  | readbackMismatch
  deriving DecidableEq, Repr

/-- Each event retains its input update or the original index columns of
its input record. The reader's reference replay fixes generations and values. -/
inductive Follows : List Step → List Event → Prop
  | nil : Follows [] []
  | dictionary {id update entries steps events} (rest : Follows steps events) :
      Follows (.dictionary id update entries :: steps) (.dictionary id update entries :: events)
  | record {indices generations batch steps events} (exactIndices : batch.map (·.indices) = indices)
      (rest : Follows steps events) :
      Follows (.record indices :: steps) (.record generations batch :: events)

namespace Internal

open Many.Writer.Internal (Budget baseFrames checkBases checkRecord debit expandBatch
  fieldOffsetsWith orderBases recordInput recordLimits)
open Many.Replacement.Internal (Cursor baseCapacity bindings generations lookup initialSlots
  recordPreparation valueLimits valueWork)
open File.Writer.Internal (assembleStream checkBody checkMetadataSize dictionaryFrame
  dictionaryInput dictionarySize fieldFragment frame)
open MetadataWriter.Wire (halfwords longs messagePrefix words)

def schemaExtra : Nat := 24

/-- A Schema table with the singleton DICTIONARY_REPLACEMENT feature.
The field vector starts at byte 40 of the payload. -/
def schemaFrameWith (fragments : List (Nat × KBytes)) : KBytes :=
  let vectorEnd := 44 + 4 * fragments.length
  let gap := Arrow.Writer.padding vectorEnd
  let offsets := fieldOffsetsWith 44 (vectorEnd + gap) fragments
  let schema := words [halfwords 12 12, halfwords 0 4, halfwords 0 8, 12, 24, 8, 0, 1] ++
    (longs [1] ++ (words (fragments.length :: offsets) ++
      (KBytes.zeros gap ++ fragments.foldr (fun (_, bytes) tail => bytes ++ tail) KBytes.empty)))
  frame (messagePrefix 1 60 0 ++ schema) KBytes.empty

def schemaFrame (fields : List Field) : KBytes :=
  schemaFrameWith (fields.map (fun field => (16, fieldFragment field)))

def mapBaseError (limits : Limits) (cause : Many.Writer.Error) : Error :=
  if cause = .encoding .entryLimit && limits.decodedEntries < limits.many.stream.entries then
    .baseDecodeLimit
  else .baseOrRecord cause

def prepare (limits : Limits) (input : Input) : Except Error (Bases × Cursor) := do
  let base := input.baseInput
  let cap := baseCapacity limits
  let budget ← (checkBases { limits.many with stream.entries := cap } base).mapError (mapBaseError limits)
  (checkMetadataSize limits.many.stream.ipc (Many.Writer.Internal.schemaSize base.fields + schemaExtra))
    |>.mapError (.baseOrRecord ∘ .encoding)
  let wire ← (debit .wireLimit budget.wire schemaExtra).mapError .baseOrRecord
  let some ordered := orderBases input.baseOrder base.bases | throw (.baseOrRecord .baseOrder)
  let active := initialSlots (input.columns.map fun (field, values) => (field, values.toArray))
  let used := cap - budget.entries
  -- checkBases reserves the final EOS bytes and the work for its frame probe.
  return (ordered, ⟨active, ⟨input.columns.length, limits.many.stream.wireBytes - wire - 8, budget.work⟩,
    limits.many.stream.entries - used, limits.decodedEntries - used, budget.records, limits.updates, budget.rows⟩)

def remainingWire (limits : Limits) (cursor : Cursor) : Nat :=
  limits.many.stream.wireBytes - cursor.wire.offset - 8

/-- Inspect at most the tightest available entry or work allowance before
running the shared budget check and sizing the update payload. -/
def boundedCountFor {α : Type} (entries : List α) (cap : Nat) : Nat :=
  if (entries.drop cap).isEmpty then entries.length else cap + 1

def boundedCount (entries : DictionaryValues) (cap : Nat) : Nat :=
  boundedCountFor entries cap

def checkUpdate (limits : Limits) (width : Nat) (before : Cursor) (id : Int) (kind : Update)
    (entries : DictionaryValues) : Except Error Cursor := do
  let refuse := Error.update before.wire.ordinal
  let some slot := lookup id before.active | throw (refuse (.stream (.unknownId id)))
  if kind == .replace && slot.generation ≥ limits.generations then throw (refuse (.generationLimit id))
  if Many.Internal.baseFrameWork width > before.wire.work then throw (refuse (.stream .workLimit))
  if before.updates = 0 then throw (refuse .updateLimit)
  let narrow := Many.Internal.forWidth limits.many width
  let current := slot.values.size
  let retained := kind.retained current
  let valueCap := valueLimits narrow before current
  let work := valueWork narrow before
  let cap := min (valueCap.stream.entries - retained) (min before.decoded (work - current))
  let count := boundedCount entries cap
  (Stream.Replacement.Internal.checkValueBudget valueCap retained current before.decoded work count)
    |>.mapError (refuse ∘ .values id)
  let batch := dictionaryInput entries
  (checkBody narrow batch).mapError (.baseOrRecord ∘ .encoding)
  let bodyLength := batch.bodySize
  let _ ← (debit .wireLimit (remainingWire limits before) (8 + dictionarySize + bodyLength))
    |>.mapError .baseOrRecord
  return before.updated narrow id kind entries current (before.updates - 1) dictionarySize bodyLength count

def checkRecordStep (limits : Limits) (fields : List Field) (before : Cursor)
    (indices : Many.Writer.RecordIndices) : Except Error (Event × Cursor) := do
  let work ← (debit .workLimit before.wire.work (recordPreparation fields.length)).mapError .baseOrRecord
  let wire := remainingWire limits before
  let budget : Budget := ⟨wire, work, before.entries, before.rows, before.records⟩
  let after ← (checkRecord limits.many fields indices budget).mapError .baseOrRecord
  let batch ← (expandBatch before.wire.ordinal (bindings before.active) indices).mapError .baseOrRecord
  let next := ⟨before.wire.ordinal + 1, before.wire.offset + (wire - after.wire), after.work⟩
  return (.record (generations before.active) batch,
    { before with wire := next, records := after.records, rows := after.rows })

def checkStep (limits : Limits) (fields : List Field) (before : Cursor) :
    Step → Except Error (Event × Cursor)
  | .dictionary id update entries =>
    (checkUpdate limits fields.length before id update entries).map fun next =>
      (.dictionary id update entries, next)
  | .record indices => checkRecordStep limits fields before indices

def checkSteps (limits : Limits) (fields : List Field) :
    Cursor → List Step → Except Error (List Event)
  | _, [] => .ok []
  | cursor, step :: rest => do
    let (event, next) ← checkStep limits fields cursor step
    let events ← checkSteps limits fields next rest
    return event :: events

def encodeStep (limits : Many.Limits) (fields : List Field) : Step → Except Error FileWriter.RecordFrame
  | .dictionary id update entries =>
    (dictionaryFrame (Many.Internal.forWidth limits fields.length) id (update == .append) entries).mapError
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
    checkSteps limits input.baseInput.fields cursor input.steps = .ok events ∧
    Many.Replacement.read limits wire =
      .ok ⟨true, input.baseInput.fields, ordered, events, .eos (wire.len - 8)⟩

def emitChecked (limits : Limits) (input : Input) :
    Except Error {wire : KBytes // Readback limits input wire} :=
  match prepared : prepare limits input with
  | .error cause => .error cause
  | .ok (ordered, cursor) =>
    match validated : checkSteps limits input.baseInput.fields cursor input.steps with
    | .error cause => .error cause
    | .ok events => do
      let bytes ← assemble limits.many input ordered
      match checked : Many.Replacement.read limits bytes with
      | .error cause => throw (.readback cause)
      | .ok trace =>
        let expected : Trace := ⟨true, input.baseInput.fields, ordered, events, .eos (bytes.len - 8)⟩
        if exact : trace = expected then
          return ⟨bytes, ordered, cursor, events, prepared, validated, checked.trans (congrArg Except.ok exact)⟩
        else throw .readbackMismatch

end Internal

/-- Write one base per ID and the ordered generation-aware steps. Return
bytes after exact typed readback through the advertised replacement reader. -/
def emit (limits : Limits) (input : Input) : Except Error KBytes :=
  (Internal.emitChecked limits input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.Stream.Many.Replacement.Writer
