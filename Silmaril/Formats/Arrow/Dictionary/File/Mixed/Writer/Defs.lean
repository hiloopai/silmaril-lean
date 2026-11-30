module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Many.Writer.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.Writer.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Writer

open Stream.Mixed.Utf8 (Batch)
open Stream.Mixed.Utf8.Writer (FieldInput RecordColumn referenceBatch)

/-- Supply fields and records in schema order. A dictionary field supplies
its full base. All full bases precede the records in the serialized file. -/
structure Input where
  columns : List FieldInput
  records : List (List RecordColumn)

def Input.fields (input : Input) : List MixedFlatField :=
  input.columns.map FieldInput.field

def Input.bases (input : Input) : Stream.Many.Bases :=
  (input.columns.filterMap FieldInput.base?).map fun (field, base) => (field.id, base)

inductive Error where
  | shape (cause : Stream.Mixed.Utf8.Writer.Error)
  | dictionaryBytesLimit
  | readback (cause : Mixed.OpenError)
  | readbackMismatch
  deriving DecidableEq, Repr

def reference (input : Input) : Option (List Batch) :=
  input.records.mapM (referenceBatch input.columns)

namespace Internal

open File.Many.Writer.Internal (assembleFramesWith footerSizeFor reserveFooter streamLimits)
open File.Writer.Internal (AssemblyOf)
open Stream.Many.Writer.Internal (baseFrames)
open Stream.Mixed.Writer.Internal (flatSchemaPayload flatSchemaPayloadSize)
open Stream.Mixed.Utf8.Writer.Internal (FieldInput.binding checkBasesWith checkRecords expandRecords recordFrames)

/-- Reserve the file's physical layout work, footer, magic and trailer in
addition to the shared mixed-schema and record charges. -/
def checkShapeAndLimits (limits : Limits) (input : Input) : Except Error Unit := do
  let ipc := limits.file.ipc
  if !(input.records.drop ipc.batches).isEmpty then
    throw (.shape (.shape (.encoding (.wire (.limit .batches)))))
  let count := input.records.length
  let shared := streamLimits limits
  let (budget, dictionaryBytes) ← (checkBasesWith shared input.columns
    (fun _ dictionaries => Many.Internal.layoutWork (dictionaries + count))).mapError .shape
  if dictionaryBytes > limits.dictionaryBytes then throw .dictionaryBytesLimit
  let fields := input.fields
  let footerBytes := footerSizeFor (flatSchemaPayloadSize fields) input.bases.length count
  let budget ← (reserveFooter ipc footerBytes budget).mapError (.shape ∘ .shape)
  let checked ← (checkRecords shared fields input.records budget).mapError .shape
  if limits.file.wireBytes - checked.wire ≥ 2^63 then
    throw (.shape (.shape (.encoding (.wire (.malformed .batchLayout)))))

def expectedRecords (input : Input) : Except Stream.Mixed.Utf8.Writer.Error (List Batch) :=
  expandRecords (input.columns.map FieldInput.binding) 0 input.records

def assemble (limits : Limits) (input : Input) : Except Error (AssemblyOf MixedFileFooter) := do
  let fields := input.fields
  let shared := streamLimits limits
  let bases ← (baseFrames shared fields.length input.bases).mapError (.shape ∘ .shape)
  let records ← (recordFrames shared fields input.records).mapError .shape
  return assembleFramesWith (flatSchemaPayload fields) (MixedFileFooter.mk fields) bases records

def LayoutMatches {limits : Limits} {wire : KBytes} (index : Index limits wire)
    (plan : AssemblyOf MixedFileFooter) : Prop :=
  index.footer = plan.footer ∧ index.layout.schemaEnd = plan.schemaEnd ∧
    index.span.start = plan.footerStart ∧ index.span.length = plan.footerLength

def Readback (limits : Limits) (input : Input) (wire : KBytes) : Prop :=
  ∃ (plan : AssemblyOf MixedFileFooter) (index : Index limits wire) (batches : List Batch),
    assemble limits input = .ok plan ∧ plan.bytes = wire ∧
    expectedRecords input = .ok batches ∧ Mixed.readIndex limits wire = .ok index ∧
    LayoutMatches index plan ∧ index.footer.fields = input.fields ∧
    index.bases = input.bases ∧ index.observe = ⟨batches, none⟩

def emitChecked (limits : Limits) (input : Input) : Except Error {wire : KBytes // Readback limits input wire} := do
  checkShapeAndLimits limits input
  match expanded : expectedRecords input with
  | .error cause => throw (.shape cause)
  | .ok batches =>
    match assembled : assemble limits input with
    | .error cause => throw cause
    | .ok plan =>
      match checked : Mixed.readIndex limits plan.bytes with
      | .error cause => throw (.readback cause)
      | .ok index =>
        if exact : (index.footer = plan.footer ∧ index.layout.schemaEnd = plan.schemaEnd ∧
            index.span.start = plan.footerStart ∧ index.span.length = plan.footerLength) ∧
            index.footer.fields = input.fields ∧ index.bases = input.bases ∧ index.observe = ⟨batches, none⟩ then
          return ⟨plan.bytes, plan, index, batches, assembled, rfl, expanded, checked, exact⟩
        else throw .readbackMismatch

end Internal

/-- Write Schema, schema-ordered full bases, caller-ordered records, EOS
and the footer. Return bytes after exact checked indexed readback. -/
def emit (limits : Limits) (input : Input) : Except Error KBytes :=
  (Internal.emitChecked limits input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Writer
