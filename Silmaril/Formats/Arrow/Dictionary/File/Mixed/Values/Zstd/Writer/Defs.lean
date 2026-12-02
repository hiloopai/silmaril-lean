module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Writer.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Writer.Defs

/-! Canonical indexed files with full typed bases and bounded BUFFER/ZSTD bodies. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Writer

open Stream.Mixed.Values (Batch)
open Stream.Mixed.Values.Zstd.Writer (Policy)
open Values.Writer (Input)

inductive Error where
  | shape (cause : Stream.Mixed.Values.Writer.Error)
  | metadata (cause : File.Writer.Error)
  | schemaNameBytesLimit (charged available : Nat)
  | wireLimit (charged available : Nat)
  | frame (role : Many.BlockRole) (cause : Stream.Mixed.Values.Zstd.Writer.Error)
  | readback (cause : Zstd.OpenError)
  | readbackMismatch
  deriving DecidableEq, Repr

namespace Internal

open BodyCompression.Stream (Budget)
open Many.Writer.Internal (streamLimits)
open Stream.Mixed.Signed.Writer.Internal (RecordPlan)
open Stream.Mixed.Values.Zstd.Writer.Internal (Remaining encodeFrameWith logicalLimits nameBytes)

abbrev Assembly := Compressed.Writer.Assembly

def prepare (limits : Limits) (input : Input) : Except Error (List RecordPlan × Nat) :=
  (Compressed.Writer.prepare (logicalLimits { typed := streamLimits limits.typed, body := limits.body })
    input).mapError .shape

def assembleUsing (limits : Limits) (policy : Policy) (fields : List MixedValueField)
    (dictionaries : List (Int × Bool × Arrow.Writer.ColumnValues)) (plans : List RecordPlan) (work : Nat) :
    Except Error Assembly := do
  let names := nameBytes fields
  if limits.body.schemaNameBytes < names then throw (.schemaNameBytesLimit names limits.body.schemaNameBytes)
  Compressed.Writer.assembleUsing {
    metadataError := .metadata
    wireLimit := .wireLimit
    mismatch := .readbackMismatch
    initial := fun wire => ⟨wire, work, limits.physicalBytes, Budget.ofLimits limits.body⟩
    wireLeft := Remaining.wire
    encode := fun ipc role before plan =>
      (encodeFrameWith 2 limits.body ipc policy before (Compressed.Writer.ordinal role) plan).mapError (.frame role)
  } limits.typed (fun ipc n before (id, delta, values) =>
    (Stream.Mixed.Values.Zstd.Writer.Internal.encodeFrameUsing 2 limits.body ipc policy before n delta
      (.base id values)).mapError (.frame (.dictionary n))) fields dictionaries plans

def assemble (limits : Limits) (policy : Policy) (input : Input) (plans : List RecordPlan) (work : Nat) :
    Except Error Assembly :=
  assembleUsing limits policy input.fields
    ((Stream.Mixed.Values.Writer.basesOf input.columns).map fun (id, values) => (id, false, values)) plans work

def LayoutMatches {limits : Limits} {wire : KBytes} (index : Index limits wire) (plan : Assembly) : Prop :=
  index.footer = plan.footer ∧ index.layout.schemaEnd = plan.schemaEnd ∧
    index.span.start = plan.footerStart ∧ index.span.length = plan.footerLength

/-- Both schemas and the footer parse from their original emitted spans. -/
def MetadataWire (limits : Limits) (input : Input) (wire : KBytes) (plan : Assembly) : Prop :=
  ((wire.slice plan.footerStart plan.footerLength).toList =
      (wire.toList.drop plan.footerStart).take plan.footerLength ∧
    readZstdMixedValueFileFooter limits.body.schemaNameBytes limits.typed.file.ipc
      (wire.slice plan.footerStart plan.footerLength) = .ok plan.footer) ∧
  ∃ size, readEnvelope limits.typed.file.ipc wire 8 = .ok (.metadata size) ∧
    (wire.slice 16 size).toList = (wire.toList.drop 16).take size ∧
    Stream.Mixed.Values.Zstd.Internal.readNormalizedSchema limits.body.schemaNameBytes limits.typed.file.ipc
      (wire.slice 16 size) = .ok (true, input.fields)

/-- Bases recover their full typed values and original dictionary-footer block. -/
def BasesWire {limits : Limits} {wire : KBytes} (input : Input) (index : Index limits wire)
    (plan : Assembly) : Prop :=
  ∀ id values, input.bases.lookup id = some values →
    ∃ (n : Nat) (base : Zstd.Internal.PlannedBase (Values.Internal.declarations index.footer.fields)
        (Many.narrow limits.typed index.footer.fields.length) wire),
      index.basePlans[n]? = some base ∧ plan.footer.dictionaries[n]? = some base.original.descriptor ∧
      base.original.block.message.kind = .dictionary id false ∧ BaseWire limits base values

def Readback (limits : Limits) (policy : Policy) (input : Input) (wire : KBytes) : Prop :=
  ∃ (plans : List RecordPlan) (work : Nat) (plan : Assembly) (index : Index limits wire) (batches : List Batch),
    prepare limits input = .ok (plans, work) ∧ assemble limits policy input plans work = .ok plan ∧
    plan.bytes = wire ∧ Values.Writer.Internal.expectedRecords input = .ok batches ∧
    Zstd.readIndex limits wire = .ok index ∧ LayoutMatches index plan ∧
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
        match checked : Zstd.readIndex limits plan.bytes with
        | .error cause => throw (.readback cause)
        | .ok index =>
          if exact : (index.footer = plan.footer ∧ index.layout.schemaEnd = plan.schemaEnd ∧
              index.span.start = plan.footerStart ∧ index.span.length = plan.footerLength) ∧
              index.footer.compressedBody = true ∧ index.footer.fields = input.fields ∧
              index.bases = input.bases ∧ index.observe = ⟨batches, none⟩ then
            return ⟨plan.bytes, plans, work, plan, index, batches, prepared, assembled, rfl, expanded, checked, exact⟩
          else throw .readbackMismatch

end Internal

/-- Emit a V5 file with full typed bases, ordered record blocks and
matching COMPRESSED_BODY schema copies. -/
def emit (limits : Limits) (policy : Policy) (input : Input) : Except Error KBytes :=
  (Internal.emitChecked limits policy input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Writer
