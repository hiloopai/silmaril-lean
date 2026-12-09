module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Writer.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Writer.Defs

/-! Canonical indexed files with full typed bases and bounded LZ4 bodies. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Writer

open Stream.Mixed.Values (Batch)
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

open Many.Writer.Internal (streamLimits)
open Stream.Mixed.Signed.Writer.Internal (RecordPlan)
open Stream.Mixed.Values.Lz4.Writer.Internal (Remaining encodeFrameUsing encodeFrameWith logicalLimits)

abbrev Assembly := Compressed.Writer.Assembly

/-- Charge the indexed reader's structural work before reserving the encoded buffers. -/
def prepare (limits : Limits) (input : Input) : Except Error (List RecordPlan × Nat) :=
  (Compressed.Writer.prepare (logicalLimits { typed := streamLimits limits.typed, body := limits.body })
    input).mapError .shape

def assembleUsing (limits : Limits) (policy : Policy) (fields : List MixedValueField)
    (dictionaries : List (Int × Bool × Arrow.Writer.ColumnValues)) (plans : List RecordPlan) (work : Nat) :
    Except Error Assembly :=
  Compressed.Writer.assembleUsing {
    metadataError := .metadata
    wireLimit := .wireLimit
    mismatch := .readbackMismatch
    initial := fun wire => ⟨wire, work, limits.physicalBytes, limits.body.expandedBytes⟩
    wireLeft := Remaining.wire
    encode := fun ipc role before plan =>
      (encodeFrameWith 2 limits.body ipc policy before (Compressed.Writer.ordinal role) plan).mapError (.frame role)
  } limits.typed (fun ipc n before (id, delta, values) =>
    (encodeFrameUsing 2 limits.body ipc policy before n delta (.base id values)).mapError (.frame (.dictionary n)))
    fields dictionaries plans

def assemble (limits : Limits) (policy : Policy) (input : Input) (plans : List RecordPlan) (work : Nat) :
    Except Error Assembly :=
  assembleUsing limits policy input.fields
    ((Stream.Mixed.Values.Writer.basesOf input.columns).map fun (id, values) => (id, false, values)) plans work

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
