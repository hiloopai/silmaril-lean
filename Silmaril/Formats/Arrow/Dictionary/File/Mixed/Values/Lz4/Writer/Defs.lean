module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Writer.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Writer.Defs

/-! Canonical indexed files with full typed bases and bounded LZ4 bodies. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Writer

open Stream.Mixed.Values (Batch physical)
open Stream.Mixed.Values.Writer (basesOf)
open Stream.Mixed.Values.Lz4.Writer (Policy)
open Values.Writer (Input)

inductive Error where
  | shape (cause : Stream.Mixed.Values.Writer.Error)
  | metadata (cause : File.Writer.Error)
  | wireLimit (charged available : Nat)
  | frame (role : Many.BlockRole) (cause : Stream.Mixed.Values.Lz4.Writer.Error)
  | readback (cause : Lz4.OpenError)
  | readbackMismatch
  deriving DecidableEq, Repr

namespace Internal

open File.Writer.Internal (AssemblyOf checkMetadataSize frame)
open Many.Writer.Internal (assembleFramesUsing footerSizeFor streamLimits)
open Stream.Many.Writer.Internal (schemaFeatureExtra schemaPayloadWithFeature)
open Stream.Mixed.Signed.Writer.Internal (RecordPlan prepareRecordList)
open Stream.Mixed.Values.Writer.Internal (fragment prepareBasesWith schemaPayloadSize)
open Stream.Mixed.Values.Lz4.Writer.Internal (Remaining encodeFrameWith logicalLimits)

abbrev Assembly := AssemblyOf Lz4MixedValueFileFooter

/-- Charge the indexed reader's structural work using the original typed
packing checks. The remaining work is for the compressed body reservations. -/
def prepare (limits : Limits) (input : Input) : Except Error (List RecordPlan × Nat) := do
  let count := limits.typed.file.ipc.batches
  if !(input.records.drop count).isEmpty then
    throw (.shape (.shape (.shape (.encoding (.wire (.limit .batches))))))
  let shared := logicalLimits { typed := streamLimits limits.typed, body := limits.body }
  let (initial, _) ← (prepareBasesWith shared input.columns
    (fun _ dictionaries => Many.Internal.layoutWork (dictionaries + input.records.length))).mapError .shape
  let (plans, remaining) ← (prepareRecordList shared (input.fields.map physical) input.records 0 initial)
    |>.mapError (.shape ∘ .shape)
  return (plans, remaining.work)

def assemble (limits : Limits) (policy : Policy) (input : Input) (plans : List RecordPlan) (work : Nat) :
    Except Error Assembly := do
  let fields := input.fields
  let bases := basesOf input.columns
  let ipc := (Many.narrow limits.typed fields.length).ipc
  let payloadSize := schemaPayloadSize fields + schemaFeatureExtra
  let schemaSize := 48 + payloadSize
  let footerSize := footerSizeFor payloadSize bases.length plans.length
  (checkMetadataSize ipc schemaSize).mapError .metadata
  (checkMetadataSize ipc footerSize).mapError .metadata
  let capacity := min limits.typed.file.wireBytes (2^63 - 1)
  let overhead := 8 + 8 + schemaSize + 8 + footerSize + 10
  if capacity < overhead then throw (.wireLimit overhead capacity)
  let wire := capacity - overhead
  let mut remaining : Remaining := ⟨wire, work, limits.physicalBytes, limits.body.expandedBytes⟩
  let mut dictionaryBytes := limits.typed.dictionaryBytes
  let mut encodedBases := []
  for ((id, values), ordinal) in bases.zipIdx do
    let bodyLimits := { limits.body with bodyBytes := min limits.body.bodyBytes dictionaryBytes }
    let (encoded, next) ← (encodeFrameWith 2 bodyLimits ipc policy remaining ordinal (.base id values))
      |>.mapError (.frame (.dictionary ordinal))
    encodedBases := encoded :: encodedBases
    dictionaryBytes := dictionaryBytes - encoded.bodyLength
    remaining := next
  let mut encodedRecords := []
  for (plan, ordinal) in plans.zipIdx do
    let (encoded, next) ← (encodeFrameWith 2 limits.body ipc policy remaining ordinal (.record plan))
      |>.mapError (.frame (.record ordinal))
    encodedRecords := encoded :: encodedRecords
    remaining := next
  let payload := schemaPayloadWithFeature 2 (fields.map fragment)
  let schema := frame (MetadataWriter.Wire.messagePrefix 1 60 0 ++ payload) KBytes.empty
  if schema.len ≠ 8 + schemaSize then throw .readbackMismatch
  let plan := assembleFramesUsing 12 schema payload (Lz4MixedValueFileFooter.mk true fields)
    encodedBases.reverse encodedRecords.reverse
  if plan.footerLength ≠ footerSize || plan.bytes.len ≠ capacity - remaining.wire then
    throw .readbackMismatch
  return plan

def LayoutMatches {limits : Limits} {wire : KBytes} (index : Index limits wire) (plan : Assembly) : Prop :=
  index.footer = plan.footer ∧ index.layout.schemaEnd = plan.schemaEnd ∧
    index.span.start = plan.footerStart ∧ index.span.length = plan.footerLength

def Readback (limits : Limits) (policy : Policy) (input : Input) (wire : KBytes) : Prop :=
  ∃ (plans : List RecordPlan) (work : Nat) (plan : Assembly) (index : Index limits wire) (batches : List Batch),
    prepare limits input = .ok (plans, work) ∧ assemble limits policy input plans work = .ok plan ∧
    plan.bytes = wire ∧ Values.Writer.Internal.expectedRecords input = .ok batches ∧
    Lz4.readIndex limits wire = .ok index ∧ LayoutMatches index plan ∧
    index.footer.compressedBody = true ∧ index.footer.fields = input.fields ∧
    index.bases = input.bases ∧ index.observe = ⟨batches, none⟩

def emitChecked (limits : Limits) (policy : Policy) (input : Input) :
    Except Error {wire : KBytes // Readback limits policy input wire} := do
  match prepared : prepare limits input with
  | .error cause => throw cause
  | .ok (plans, work) =>
    match expanded : Values.Writer.Internal.expectedRecords input with
    | .error cause => throw (.shape cause)
    | .ok batches =>
      match assembled : assemble limits policy input plans work with
      | .error cause => throw cause
      | .ok plan =>
        match checked : Lz4.readIndex limits plan.bytes with
        | .error cause => throw (.readback cause)
        | .ok index =>
          if exact : (index.footer = plan.footer ∧ index.layout.schemaEnd = plan.schemaEnd ∧
              index.span.start = plan.footerStart ∧ index.span.length = plan.footerLength) ∧
              index.footer.compressedBody = true ∧ index.footer.fields = input.fields ∧
              index.bases = input.bases ∧ index.observe = ⟨batches, none⟩ then
            return ⟨plan.bytes, plans, work, plan, index, batches, prepared, assembled, rfl, expanded, checked, exact⟩
          else throw .readbackMismatch

end Internal

/-- Emit a modern V5 file with one full typed base per ID, ordered record
blocks and a footer with the matching compression feature. -/
def emit (limits : Limits) (policy : Policy) (input : Input) : Except Error KBytes :=
  (Internal.emitChecked limits policy input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Writer
