module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Many.Writer.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer.Defs

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Writer

open Stream.Mixed.Values (Batch Bases physical)
open Stream.Mixed.Values.Writer (FieldInput basesOf observeBase referenceRecords)
open Stream.Mixed.Signed.Writer (RecordColumn)

/-- Supply fields and record columns in schema order. The file writes one
typed base per dictionary ID in schema order, followed by ordered records. -/
structure Input where
  columns : List FieldInput
  records : List (List RecordColumn)

def Input.fields (input : Input) : List MixedValueField :=
  input.columns.map FieldInput.field

def Input.bases (input : Input) : Bases :=
  (basesOf input.columns).map observeBase

inductive Error where
  | shape (cause : Stream.Mixed.Values.Writer.Error)
  | dictionaryBytesLimit
  | readback (cause : Values.OpenError)
  | readbackMismatch
  deriving DecidableEq, Repr

def reference (input : Input) : Option (List Batch) :=
  referenceRecords input.columns input.records

namespace Internal

open File.Many.Writer.Internal (assembleFramesWith footerSizeFor reserveFooter streamLimits)
open File.Writer.Internal (AssemblyOf)
open Stream.Mixed.Signed.Writer.Internal (RecordPlan emitRecord layoutError prepareRecordList)
open Stream.Mixed.Values.Writer.Internal (baseFrames expandRecords prepareBasesWith schemaPayload schemaPayloadSize)

/-- Reserve canonical file framing and all reader budgets before encoding
typed bases or record slots. -/
def prepare (limits : Limits) (input : Input) : Except Error (List RecordPlan) := do
  let ipc := limits.file.ipc
  if !(input.records.drop ipc.batches).isEmpty then
    throw (.shape (.shape (.shape (.encoding (.wire (.limit .batches))))))
  let count := input.records.length
  let shared := streamLimits limits
  let (budget, dictionaryBytes) ← (prepareBasesWith shared input.columns
    (fun _ dictionaries => Many.Internal.layoutWork (dictionaries + count))).mapError .shape
  if dictionaryBytes > limits.dictionaryBytes then throw .dictionaryBytesLimit
  let fields := input.fields
  let footerBytes := footerSizeFor (schemaPayloadSize fields) (basesOf input.columns).length count
  let budget ← (reserveFooter ipc footerBytes budget).mapError (.shape ∘ .shape ∘ .shape)
  let (plans, checked) ← (prepareRecordList shared (fields.map physical) input.records 0 budget).mapError
    (.shape ∘ .shape)
  if limits.file.wireBytes - checked.wire ≥ 2^63 then throw (.shape (.shape layoutError))
  return plans

def expectedRecords (input : Input) : Except Stream.Mixed.Values.Writer.Error (List Batch) :=
  expandRecords input.columns input.records 0

def assemble (limits : Limits) (input : Input) (plans : List RecordPlan) :
    Except Error (AssemblyOf MixedValueFileFooter) := do
  let fields := input.fields
  let bases ← (baseFrames (streamLimits limits) fields.length (basesOf input.columns)).mapError
    (.shape ∘ .shape ∘ .shape)
  let records ← (plans.mapM (emitRecord (Many.narrow limits fields.length).ipc)).mapError (.shape ∘ .shape)
  return assembleFramesWith (schemaPayload fields) (MixedValueFileFooter.mk fields) bases records

def LayoutMatches {limits : Limits} {wire : KBytes} (index : Index limits wire)
    (plan : AssemblyOf MixedValueFileFooter) : Prop :=
  index.footer = plan.footer ∧ index.layout.schemaEnd = plan.schemaEnd ∧
    index.span.start = plan.footerStart ∧ index.span.length = plan.footerLength

def Readback (limits : Limits) (input : Input) (wire : KBytes) : Prop :=
  ∃ (plans : List RecordPlan) (plan : AssemblyOf MixedValueFileFooter) (index : Index limits wire)
    (batches : List Batch), prepare limits input = .ok plans ∧ assemble limits input plans = .ok plan ∧
    plan.bytes = wire ∧ expectedRecords input = .ok batches ∧ Values.readIndex limits wire = .ok index ∧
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
        match checked : Values.readIndex limits plan.bytes with
        | .error cause => throw (.readback cause)
        | .ok index =>
          if exact : (index.footer = plan.footer ∧ index.layout.schemaEnd = plan.schemaEnd ∧
              index.span.start = plan.footerStart ∧ index.span.length = plan.footerLength) ∧
              index.footer.fields = input.fields ∧ index.bases = input.bases ∧
              index.observe = ⟨batches, none⟩ then
            return ⟨plan.bytes, plans, plan, index, batches, prepared, assembled, rfl, expanded, checked, exact⟩
          else throw .readbackMismatch

end Internal

/-- Emit a bounded uncompressed V5 file with full typed bases and ordered
records. Return bytes after exact checked readback by the public indexed reader. -/
def emit (limits : Limits) (input : Input) : Except Error KBytes :=
  (Internal.emitChecked limits input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Writer
