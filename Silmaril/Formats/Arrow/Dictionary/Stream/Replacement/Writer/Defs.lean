module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Replacement.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Writer.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Replacement.Writer

/-- Dictionary steps explicitly select a full replacement or an append.
A record supplies only indices into the dictionary active at its frame. -/
inductive Step where
  | dictionary (update : Update) (entries : DictionaryValues)
  | record (indices : Indices)
  deriving DecidableEq, Repr

structure Input where
  field : Field
  base : DictionaryValues
  steps : List Step

inductive Error where
  | encoding (cause : File.Writer.Error)
  | wireLimit
  | step (ordinal : Nat) (cause : Replacement.Error)
  | readback (cause : Stream.OpenError)
  | readbackMismatch
  deriving DecidableEq, Repr

def referenceStep (generation : Nat) (dictionary : DictionaryValues) :
    Step → Option (Event × Nat × DictionaryValues)
  | .dictionary update entries =>
    some (.dictionary update entries, update.generation generation, update.values dictionary entries)
  | .record indices =>
    (referenceExpand dictionary indices).map fun values =>
      (.record generation ⟨indices, values⟩, generation, dictionary)

/-- Interpret each step using the generation and dictionary left by the
preceding steps. Generation zero is the supplied base. -/
def reference (generation : Nat) (dictionary : DictionaryValues) : List Step → Option (List Event)
  | [] => some []
  | step :: rest => do
    let (event, nextGeneration, nextDictionary) ← referenceStep generation dictionary step
    let events ← reference nextGeneration nextDictionary rest
    return event :: events

namespace Internal

open File.Writer.Internal MetadataWriter.Wire

/-- The replacement Schema table starts at byte 12 of its payload. Its
feature vector holds DICTIONARY_REPLACEMENT, with the field vector following. -/
def replacementSchema (field : Field) : KBytes :=
  let payload := words [halfwords 12 12, halfwords 0 4, halfwords 0 8, 12, 24, 8, 0, 1] ++
    (longs [1] ++ (words [1, 20] ++ fieldFragment field))
  frame (messagePrefix 1 60 0 ++ payload) KBytes.empty

def replacementSchemaExtra : Nat := 24

def debitWire (remaining bytes : Nat) : Except Error Nat :=
  if bytes > remaining then .error .wireLimit else .ok (remaining - bytes)

/-- Charge the entire stream before encoding. Replacements reset the active
entry count and preserve the cumulative decode and work charges. -/
def checkShapeAndLimits (limits : Limits) (input : Input) : Except Error Bool := do
  let ipc := limits.stream.ipc
  (checkId input.field.id).mapError .encoding
  (checkMetadataSize ipc (schemaSize input.field)).mapError .encoding
  (checkMetadataSize ipc dictionarySize).mapError .encoding
  let base := dictionaryInput input.base
  (Replacement.Internal.checkValueBudget limits 0 0 limits.decodedEntries limits.dictionaryWork
    base.rowCount).mapError (.step 0)
  (checkBody limits.stream base).mapError .encoding
  let mut wire ← debitWire limits.stream.wireBytes
    (8 + schemaSize input.field + 8 + dictionarySize + base.bodySize + 8)
  let mut size := base.rowCount
  let mut decoded := limits.decodedEntries - size
  let mut work := limits.dictionaryWork - size
  let mut updates := limits.updates
  let mut batches := ipc.batches
  let mut rows := limits.stream.totalRows
  let mut ordinal := 1
  let mut advertised := false
  for step in input.steps do
    match step with
    | .dictionary update entries =>
      if updates = 0 then throw (.step ordinal .updateLimit)
      let batch := dictionaryInput entries
      let retained := update.retained size
      (Replacement.Internal.checkValueBudget limits retained size decoded work batch.rowCount).mapError (.step ordinal)
      (checkBody limits.stream batch).mapError .encoding
      if update == .replace && !advertised then
        (checkMetadataSize ipc (schemaSize input.field + replacementSchemaExtra)).mapError .encoding
        wire ← debitWire wire replacementSchemaExtra
        advertised := true
      wire ← debitWire wire (8 + dictionarySize + batch.bodySize)
      work := work - (size + batch.rowCount)
      size := retained + batch.rowCount
      decoded := decoded - batch.rowCount
      updates := updates - 1
    | .record indices =>
      if batches = 0 then throw (.step ordinal (.stream .batchLimit))
      let batch := recordInput input.field indices
      if batch.rowCount > rows then throw (.step ordinal (.stream .rowLimit))
      (checkMetadataSize ipc recordSize).mapError .encoding
      (checkBody limits.stream batch).mapError .encoding
      wire ← debitWire wire (8 + recordSize + batch.bodySize)
      rows := rows - batch.rowCount
      batches := batches - 1
    ordinal := ordinal + 1
  return advertised

/-- Check indices against the active array. A replacement discards the old
array and advances its generation before the next record. -/
def interpret (generation : Nat) (dictionary : Array (Option String)) (ordinal : Nat) :
    List Step → Except Error (List Event)
  | [] => .ok []
  | .dictionary update entries :: rest => do
    let events ← interpret (update.generation generation) (update.apply dictionary entries) (ordinal + 1) rest
    return .dictionary update entries :: events
  | .record indices :: rest => do
    let values ← (Stream.Internal.expandFrom dictionary indices 0).mapError (.step ordinal ∘ .stream)
    let events ← interpret generation dictionary (ordinal + 1) rest
    return .record generation ⟨indices, values⟩ :: events

def encodeStep (limits : Stream.Limits) (field : Field) :
    Step → Except File.Writer.Error FileWriter.RecordFrame
  | .dictionary update entries => dictionaryFrame limits field.id (update == .append) entries
  | .record indices => recordFrame limits field indices

def assemble (limits : Stream.Limits) (advertised : Bool) (input : Input) : Except File.Writer.Error KBytes := do
  let base ← dictionaryFrame limits input.field.id false input.base
  let frames ← input.steps.mapM (encodeStep limits input.field)
  let schema := if advertised then replacementSchema input.field else schemaFrame input.field
  return assembleStream schema base frames

def Readback (limits : Limits) (input : Input) (wire : KBytes) : Prop :=
  ∃ events, interpret 0 input.base.toArray 1 input.steps = .ok events ∧
    Replacement.read limits wire = .ok ⟨input.field, some input.base, events, .eos (wire.len - 8)⟩

def emitChecked (limits : Limits) (input : Input) :
    Except Error {wire : KBytes // Readback limits input wire} := do
  let advertised ← checkShapeAndLimits limits input
  match interpreted : interpret 0 input.base.toArray 1 input.steps with
  | .error cause => throw cause
  | .ok events =>
    let bytes ← (assemble limits.stream advertised input).mapError .encoding
    let expected : Trace := ⟨input.field, some input.base, events, .eos (bytes.len - 8)⟩
    match checked : Replacement.read limits bytes with
    | .error cause => throw (.readback cause)
    | .ok trace =>
      if exact : trace = expected then
        return ⟨bytes, events, interpreted, by rw [checked, exact]⟩
      else
        throw .readbackMismatch

end Internal

/-- Write the base and ordered steps for one dictionary ID. Return bytes
after the replacement reader certifies the exact generation-aware trace. -/
def emit (limits : Limits) (input : Input) : Except Error KBytes :=
  (Internal.emitChecked limits input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.Stream.Replacement.Writer
