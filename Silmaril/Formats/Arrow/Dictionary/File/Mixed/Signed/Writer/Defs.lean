module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Signed.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Many.Writer.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Signed.Writer

open Stream.Mixed.Signed (Batch)
open Stream.Mixed.Signed.Writer (FieldInput RecordColumn referenceBatch)

/-- Supply columns and records in schema order. Each dictionary supplies its
full base, which is written in schema order before the record frames. -/
structure Input where
  columns : List FieldInput
  records : List (List RecordColumn)

def Input.fields (input : Input) : List SignedMixedField :=
  input.columns.map FieldInput.field

def Input.bases (input : Input) : Stream.Many.Bases :=
  (input.columns.filterMap FieldInput.base?).map fun (field, values) => (field.id, values)

inductive Error where
  | shape (cause : Stream.Mixed.Signed.Writer.Error)
  | dictionaryBytesLimit
  | readback (cause : Signed.OpenError)
  | readbackMismatch
  deriving DecidableEq, Repr

def reference (input : Input) : Option (List Batch) :=
  input.records.mapM (referenceBatch input.columns)

namespace Internal

open File.Many.Writer.Internal (assembleFramesWith footerSizeFor reserveFooter streamLimits)
open File.Writer.Internal (AssemblyOf)
open Stream.Many.Writer.Internal (baseFrames)
open Stream.Mixed.Signed.Writer.Internal (RecordPlan emitRecord expandRecords layoutError prepareBases
  prepareRecordList schemaPayload schemaPayloadSize)

/-- Reserve schema, bases, width-dependent record work and the complete
file framing before allocating wire buffers. -/
def prepare (limits : Limits) (input : Input) : Except Error (List RecordPlan) := do
  let ipc := limits.file.ipc
  if !(input.records.drop ipc.batches).isEmpty then
    throw (.shape (.shape (.encoding (.wire (.limit .batches)))))
  let count := input.records.length
  let shared := streamLimits limits
  let (budget, dictionaryBytes) ← (prepareBases shared input.columns
    (fun _ dictionaries => Many.Internal.layoutWork (dictionaries + count))).mapError .shape
  if dictionaryBytes > limits.dictionaryBytes then throw .dictionaryBytesLimit
  let footerBytes := footerSizeFor (schemaPayloadSize input.fields) input.bases.length count
  let budget ← (reserveFooter ipc footerBytes budget).mapError (.shape ∘ .shape)
  let (plans, checked) ← (prepareRecordList shared input.fields input.records 0 budget).mapError .shape
  if limits.file.wireBytes - checked.wire ≥ 2^63 then throw (.shape layoutError)
  return plans

def expectedRecords (input : Input) : Except Stream.Mixed.Signed.Writer.Error (List Batch) :=
  expandRecords input.columns input.records 0

def assemble (limits : Limits) (input : Input) (plans : List RecordPlan) :
    Except Error (AssemblyOf SignedMixedFileFooter) := do
  let fields := input.fields
  let bases ← (baseFrames (streamLimits limits) fields.length input.bases).mapError (.shape ∘ .shape)
  let records ← (plans.mapM (emitRecord (Many.narrow limits fields.length).ipc)).mapError .shape
  return assembleFramesWith (schemaPayload fields) (SignedMixedFileFooter.mk fields) bases records

def LayoutMatches {limits : Limits} {wire : KBytes} (index : Index limits wire)
    (plan : AssemblyOf SignedMixedFileFooter) : Prop :=
  index.footer = plan.footer ∧ index.layout.schemaEnd = plan.schemaEnd ∧
    index.span.start = plan.footerStart ∧ index.span.length = plan.footerLength

def Readback (limits : Limits) (input : Input) (wire : KBytes) : Prop :=
  ∃ (plans : List RecordPlan) (plan : AssemblyOf SignedMixedFileFooter) (index : Index limits wire)
    (batches : List Batch), prepare limits input = .ok plans ∧ assemble limits input plans = .ok plan ∧
    plan.bytes = wire ∧ expectedRecords input = .ok batches ∧ Signed.readIndex limits wire = .ok index ∧
    LayoutMatches index plan ∧ index.footer.fields = input.fields ∧
    index.bases = input.bases ∧ index.observe = ⟨batches, none⟩

def emitChecked (limits : Limits) (input : Input) : Except Error {wire : KBytes // Readback limits input wire} := do
  match prepared : prepare limits input with
  | .error cause => throw cause
  | .ok plans =>
    match expanded : expectedRecords input with
    | .error cause => throw (.shape cause)
    | .ok batches =>
      match assembled : assemble limits input plans with
      | .error cause => throw cause
      | .ok plan =>
        match checked : Signed.readIndex limits plan.bytes with
        | .error cause => throw (.readback cause)
        | .ok index =>
          if exact : (index.footer = plan.footer ∧ index.layout.schemaEnd = plan.schemaEnd ∧
              index.span.start = plan.footerStart ∧ index.span.length = plan.footerLength) ∧
              index.footer.fields = input.fields ∧ index.bases = input.bases ∧
              index.observe = ⟨batches, none⟩ then
            return ⟨plan.bytes, plans, plan, index, batches, prepared, assembled, rfl, expanded, checked, exact⟩
          else throw .readbackMismatch

end Internal

/-- Emit bounded V5 files with canonical physical layout and exact indexed
readback. Index errors identify the zero-based record and schema column. -/
def emit (limits : Limits) (input : Input) : Except Error KBytes :=
  (Internal.emitChecked limits input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Signed.Writer
