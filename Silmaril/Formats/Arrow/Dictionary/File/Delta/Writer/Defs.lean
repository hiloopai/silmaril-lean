module

public import Silmaril.Formats.Arrow.Dictionary.File.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Writer.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Delta.Writer

/-- One full dictionary followed by append-only updates for the same field.
Every record supplies indices into the final dictionary. -/
structure Input where
  field : Field
  base : Stream.DictionaryValues
  deltas : List Stream.DictionaryValues
  batches : List Stream.Indices

def Input.dictionary (input : Input) : Stream.DictionaryValues :=
  input.base ++ input.deltas.flatten

inductive Error where
  | file (cause : File.Writer.Error)
  | deltaLimit
  | dictionary (ordinal : Nat) (cause : DictionaryError)
  | readback (cause : OpenError)
  deriving DecidableEq, Repr

namespace Internal

open File.Writer.Internal

/-- Validate the inputs and subtract the reader's exact dictionary charges
before encoding any body. Every update is charged, even an empty append. -/
def checkShapeAndLimits (limits : Limits) (input : Input) : Except Error Unit := do
  (checkId input.field.id).mapError .file
  let deltas := input.deltas.length
  if deltas > limits.deltas then throw .deltaLimit
  (checkMetadataAndRecordCounts limits.file input.field (deltas + 1) input.batches).mapError .file
  let mut budget : Delta.Internal.Budget := ⟨limits.dictionaryBytes, limits.file.entries, limits.dictionaryWork, 0⟩
  for (values, ordinal) in (input.base :: input.deltas).zipIdx do
    let batch := dictionaryInput values
    budget ← (budget.debitSize batch.bodySize batch.rowCount).mapError (.dictionary ordinal)
    (Arrow.Writer.checkInput (physicalLimits limits.file) batch).mapError (Error.file ∘ .wire)
  let recordBodies ← (checkRecordBodies limits.file input.field input.batches).mapError .file
  (checkFileSize limits.file input.field (deltas + 1) (limits.dictionaryBytes - budget.bytes)
    input.batches.length recordBodies).mapError .file

def assemble (limits : File.Limits) (input : Input) : Except File.Writer.Error (AssemblyOf DeltaFileFooter) := do
  let base ← dictionaryFrame limits input.field.id false input.base
  let deltas ← input.deltas.mapM (dictionaryFrame limits input.field.id true)
  let records ← recordFrames limits input.field input.batches
  return assembleFrames input.field base deltas records

/-- The decoded row counts locate the exact boundary of each append within
the concatenated dictionary, including zero-row updates. -/
def UpdateSizes {limits : Limits} {wire : KBytes} (index : Index limits wire) (input : Input) : Prop :=
  index.base.block.message.metadata.rowCount :: index.deltas.map (·.block.message.metadata.rowCount) =
    (input.base :: input.deltas).map List.length

instance {limits : Limits} {wire : KBytes} (index : Index limits wire) (input : Input) :
    Decidable (UpdateSizes index input) := by
  unfold UpdateSizes
  infer_instance

def Readback (limits : Limits) (input : Input) (wire : KBytes) : Prop :=
  ∃ (batches : List Stream.Batch) (index : Index limits wire),
    expandBatches input.dictionary.toArray 0 input.batches = .ok batches ∧
    readIndex limits wire = .ok index ∧ index.footer.field = input.field ∧
    index.dictionary.toList = input.dictionary ∧ UpdateSizes index input ∧
    index.observe = ⟨batches, none⟩

def emitChecked (limits : Limits) (input : Input) :
    Except Error {wire : KBytes // Readback limits input wire} := do
  checkShapeAndLimits limits input
  match expanded : expandBatches input.dictionary.toArray 0 input.batches with
  | .error cause => throw (.file cause)
  | .ok batches =>
    let plan ← (assemble limits.file input).mapError .file
    match read : readIndex limits plan.bytes with
    | .error cause => throw (.readback cause)
    | .ok index =>
      if exact : (index.footer = plan.footer ∧ index.schemaEnd = plan.schemaEnd ∧
          index.span.start = plan.footerStart ∧ index.span.length = plan.footerLength) ∧
          index.footer.field = input.field ∧ index.dictionary.toList = input.dictionary ∧
            UpdateSizes index input ∧ index.observe = ⟨batches, none⟩ then
        return ⟨plan.bytes, batches, index, expanded, read, exact.2⟩
      else
        throw (.file .readbackMismatch)

end Internal

/-- Write one base, the explicit deltas, and the records. The opt-in file
reader certifies every descriptor, update size, and ordered typed batch. -/
def emit (limits : Limits) (input : Input) : Except Error KBytes :=
  (Internal.emitChecked limits input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.File.Delta.Writer
