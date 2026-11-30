module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Integer.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Many.Writer.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Writer.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Integer.Writer

open Stream.Mixed.Integer (Batch)
open Stream.Mixed.Integer.Writer (FieldInput basesOf referenceRecords)
open Stream.Mixed.Signed.Writer (RecordColumn)

/-- Fields and record columns follow schema order. Each dictionary supplies
one full base, written in schema order before the record frames. -/
structure Input where
  columns : List FieldInput
  records : List (List RecordColumn)

def Input.fields (input : Input) : List IntegerMixedField :=
  input.columns.map FieldInput.field

def Input.bases (input : Input) : Stream.Many.Bases := basesOf input.columns

inductive Error where
  | shape (cause : Stream.Mixed.Integer.Writer.Error)
  | dictionaryBytesLimit
  | readback (cause : Integer.OpenError)
  | readbackMismatch
  deriving DecidableEq, Repr

def reference (input : Input) : Option (List Batch) :=
  referenceRecords input.columns input.records

namespace Internal

open File.Many.Writer.Internal (assembleFramesWith footerSizeFor reserveFooter streamLimits)
open File.Writer.Internal (AssemblyOf)
open Stream.Many.Writer.Internal (baseFrames)
open Stream.Mixed.Signed.Writer.Internal (RecordPlan emitRecord layoutError)
open Stream.Mixed.Integer.Writer.Internal (expandRecords prepareBases prepareRecordList schemaPayload schemaPayloadSize)

/-- Reserve the complete file framing and the reader's aggregate limits
before allocating schema, dictionary or record wire buffers. -/
def prepare (limits : Limits) (input : Input) : Except Error (List RecordPlan) := do
  let ipc := limits.file.ipc
  if !(input.records.drop ipc.batches).isEmpty then
    throw (.shape (.shape (.shape (.encoding (.wire (.limit .batches))))))
  let count := input.records.length
  let shared := streamLimits limits
  let (budget, dictionaryBytes) ← (prepareBases shared input.columns
    (fun _ dictionaries => Many.Internal.layoutWork (dictionaries + count))).mapError .shape
  if dictionaryBytes > limits.dictionaryBytes then throw .dictionaryBytesLimit
  let footerBytes := footerSizeFor (schemaPayloadSize input.fields) input.bases.length count
  let budget ← (reserveFooter ipc footerBytes budget).mapError (.shape ∘ .shape ∘ .shape)
  let (plans, checked) ← (prepareRecordList shared input.fields input.records 0 budget).mapError .shape
  if limits.file.wireBytes - checked.wire ≥ 2^63 then throw (.shape (.shape layoutError))
  return plans

def expectedRecords (input : Input) : Except Stream.Mixed.Integer.Writer.Error (List Batch) :=
  expandRecords input.columns input.records 0

def assemble (limits : Limits) (input : Input) (plans : List RecordPlan) :
    Except Error (AssemblyOf IntegerMixedFileFooter) := do
  let fields := input.fields
  let bases ← (baseFrames (streamLimits limits) fields.length input.bases).mapError (.shape ∘ .shape ∘ .shape)
  let records ← (plans.mapM (emitRecord (Many.narrow limits fields.length).ipc)).mapError (.shape ∘ .shape)
  return assembleFramesWith (schemaPayload fields) (IntegerMixedFileFooter.mk fields) bases records

def LayoutMatches {limits : Limits} {wire : KBytes} (index : Index limits wire)
    (plan : AssemblyOf IntegerMixedFileFooter) : Prop :=
  index.footer = plan.footer ∧ index.layout.schemaEnd = plan.schemaEnd ∧
    index.span.start = plan.footerStart ∧ index.span.length = plan.footerLength

def Readback (limits : Limits) (input : Input) (wire : KBytes) : Prop :=
  ∃ (plans : List RecordPlan) (plan : AssemblyOf IntegerMixedFileFooter) (index : Index limits wire)
    (batches : List Batch), prepare limits input = .ok plans ∧ assemble limits input plans = .ok plan ∧
    plan.bytes = wire ∧ expectedRecords input = .ok batches ∧ Integer.readIndex limits wire = .ok index ∧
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
        match checked : Integer.readIndex limits plan.bytes with
        | .error cause => throw (.readback cause)
        | .ok index =>
          if exact : (index.footer = plan.footer ∧ index.layout.schemaEnd = plan.schemaEnd ∧
              index.span.start = plan.footerStart ∧ index.span.length = plan.footerLength) ∧
              index.footer.fields = input.fields ∧ index.bases = input.bases ∧
              index.observe = ⟨batches, none⟩ then
            return ⟨plan.bytes, plans, plan, index, batches, prepared, assembled, rfl, expanded, checked, exact⟩
          else throw .readbackMismatch

end Internal

/-- Emit bounded V5 files with signed or unsigned dictionary indices,
full bases and canonical physical order. Every live index passes wire
representability and per-ID bounds before encoding. -/
def emit (limits : Limits) (input : Input) : Except Error KBytes :=
  (Internal.emitChecked limits input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Integer.Writer
