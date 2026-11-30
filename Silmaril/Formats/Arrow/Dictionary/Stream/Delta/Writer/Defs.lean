module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Writer.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Delta.Writer

/-- Caller-supplied steps after the initial base. A record's indices refer
to the entries available at this step. -/
inductive Step where
  | append (entries : DictionaryValues)
  | record (indices : Indices)
  deriving DecidableEq, Repr

structure Input where
  field : Field
  base : DictionaryValues
  steps : List Step

inductive Error where
  | encoding (cause : File.Writer.Error)
  | wireLimit
  | step (ordinal : Nat) (cause : Delta.Error)
  | readback (cause : Stream.OpenError)
  | readbackMismatch
  deriving DecidableEq, Repr

def referenceStep (dictionary : DictionaryValues) : Step → Option (Event × DictionaryValues)
  | .append entries => some (.append entries, dictionary ++ entries)
  | .record indices =>
    (referenceExpand dictionary indices).map fun values => (.record ⟨indices, values⟩, dictionary)

/-- Reference interpretation in wire order. An append extends only the
dictionary used to interpret the remaining steps. -/
def reference (dictionary : DictionaryValues) : List Step → Option (List Event)
  | [] => some []
  | step :: rest => do
    let (event, next) ← referenceStep dictionary step
    let events ← reference next rest
    return event :: events

namespace Internal

open File.Writer.Internal

def checkBody (limits : Stream.Limits) (batch : Arrow.Writer.BatchInput) : Except Error Unit :=
  (Arrow.Writer.checkInput (physicalLimits limits) batch).mapError (Error.encoding ∘ .wire)

def debitWire (remaining bytes : Nat) : Except Error Nat :=
  if bytes > remaining then .error .wireLimit else .ok (remaining - bytes)

/-- Check both counts, the running dictionary budget, and every frame's
size before allocating bodies. The wire budget includes Schema and EOS. -/
def checkShapeAndLimits (limits : Limits) (input : Input) : Except Error Unit := do
  let ipc := limits.stream.ipc
  (checkId input.field.id).mapError .encoding
  (checkMetadataSize ipc (schemaSize input.field)).mapError .encoding
  (checkMetadataSize ipc dictionarySize).mapError .encoding
  let base := dictionaryInput input.base
  (Delta.Internal.checkValueBudget limits 0 limits.dictionaryWork base.rowCount).mapError (.step 0)
  checkBody limits.stream base
  let mut wire ← debitWire limits.stream.wireBytes
    (8 + schemaSize input.field + 8 + dictionarySize + base.bodySize + 8)
  let mut size := base.rowCount
  let mut work := limits.dictionaryWork - size
  let mut deltas := limits.deltas
  let mut batches := ipc.batches
  let mut rows := limits.stream.totalRows
  let mut ordinal := 1
  for step in input.steps do
    match step with
    | .append entries =>
      if deltas = 0 then throw (.step ordinal .deltaLimit)
      let batch := dictionaryInput entries
      (Delta.Internal.checkValueBudget limits size work batch.rowCount).mapError (.step ordinal)
      checkBody limits.stream batch
      wire ← debitWire wire (8 + dictionarySize + batch.bodySize)
      size := size + batch.rowCount
      work := work - size
      deltas := deltas - 1
    | .record indices =>
      if batches = 0 then throw (.step ordinal (.stream .batchLimit))
      let batch := recordInput input.field indices
      if batch.rowCount > rows then throw (.step ordinal (.stream .rowLimit))
      (checkMetadataSize ipc recordSize).mapError .encoding
      checkBody limits.stream batch
      wire ← debitWire wire (8 + recordSize + batch.bodySize)
      rows := rows - batch.rowCount
      batches := batches - 1
    ordinal := ordinal + 1

/-- Validate and expand each record using the array at its own stream step.
The ordinal counts the base and every completed step after Schema. -/
def interpret (dictionary : Array (Option String)) (ordinal : Nat) :
    List Step → Except Error (List Event)
  | [] => .ok []
  | .append entries :: rest => do
    let events ← interpret (dictionary ++ entries) (ordinal + 1) rest
    return .append entries :: events
  | .record indices :: rest => do
    let values ← (Stream.Internal.expandFrom dictionary indices 0).mapError (.step ordinal ∘ .stream)
    let events ← interpret dictionary (ordinal + 1) rest
    return .record ⟨indices, values⟩ :: events

def encodeStep (limits : Stream.Limits) (field : Field) :
    Step → Except File.Writer.Error FileWriter.RecordFrame
  | .append entries => dictionaryFrame limits field.id true entries
  | .record indices => recordFrame limits field indices

def assemble (limits : Stream.Limits) (input : Input) : Except File.Writer.Error KBytes := do
  let base ← dictionaryFrame limits input.field.id false input.base
  let frames ← input.steps.mapM (encodeStep limits input.field)
  let suffix := frames.foldr (fun frame tail => frame.bytes ++ tail) StreamWriter.eos
  return (schemaFrame input.field ++ (base.bytes ++ suffix)).canon 4096

def Readback (limits : Limits) (input : Input) (wire : KBytes) : Prop :=
  ∃ events trace, interpret input.base.toArray 1 input.steps = .ok events ∧
    Delta.read limits wire = .ok trace ∧ trace.field = input.field ∧ trace.base = some input.base ∧
    trace.events = events ∧ trace.termination = .eos (wire.len - 8)

def emitChecked (limits : Limits) (input : Input) :
    Except Error {wire : KBytes // Readback limits input wire} := do
  checkShapeAndLimits limits input
  match interpreted : interpret input.base.toArray 1 input.steps with
  | .error cause => throw cause
  | .ok events =>
    let bytes ← (assemble limits.stream input).mapError .encoding
    match checked : Delta.read limits bytes with
    | .error cause => throw (.readback cause)
    | .ok trace =>
      if exact : trace.field = input.field ∧ trace.base = some input.base ∧ trace.events = events ∧
          trace.termination = .eos (bytes.len - 8) then
        return ⟨bytes, events, trace, interpreted, checked, exact⟩
      else
        throw .readbackMismatch

end Internal

/-- Write a modern V5 Schema, one full dictionary, the caller's ordered
record and append steps, and EOS. Return bytes after the public append-only
reader certifies the exact trace. -/
def emit (limits : Limits) (input : Input) : Except Error KBytes :=
  (Internal.emitChecked limits input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.Stream.Delta.Writer
