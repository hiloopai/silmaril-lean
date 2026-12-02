module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Writer.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Writer.Defs

/-! Canonical indexed BUFFER/ZSTD files with typed append-only dictionary updates. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta.Writer

open Stream.Mixed.Values (Batch)
open Stream.Mixed.Values.Zstd.Writer (Policy)
open Values.Delta.Writer (Input)
open Zstd.Writer.Internal (Assembly)

inductive Error where
  | planning (cause : Values.Delta.Writer.Error)
  | encoding (cause : Zstd.Writer.Error)
  | readback (cause : Delta.OpenError)
  | readbackMismatch
  deriving DecidableEq, Repr

namespace Internal

open Stream.Mixed.Signed.Writer.Internal (RecordPlan)
open Stream.Mixed.Values.Writer.Internal (Binding)
open Stream.Mixed.Values.Zstd.Writer.Internal (logicalLimits)
open File.Many.Writer.Internal (streamLimits)
open Values.Delta.Writer.Internal (prepareWithWork expectedRecords)
open _root_.Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta.Internal (codec)

/-- The typed plan measures logical bodies. The canonical assembler checks
each measured physical dictionary body against the original dictionary cap. -/
def planningLimits (limits : Limits) : Values.Delta.Limits :=
  let many := limits.typed.many
  let logical := logicalLimits { typed := streamLimits many, body := limits.body }
  { limits.typed with many := { many with
    file := logical.stream
    dictionaryBytes := many.dictionaryBytes + limits.body.expandedBytes } }

def prepare (limits : Limits) (input : Input) : Except Error (List RecordPlan × Nat) :=
  (prepareWithWork (planningLimits limits) input).mapError .planning

def assemble (limits : Limits) (policy : Policy) (input : Input) (plans : List RecordPlan)
    (work : Nat) : Except Error Assembly :=
  (Zstd.Writer.Internal.assembleUsing (codec limits) policy input.fields
    (input.updates.map fun update => (update.id, update.delta, update.values)) plans work).mapError .encoding

def LayoutMatches {limits : Limits} {wire : KBytes} (index : Index limits wire) (plan : Assembly) : Prop :=
  index.footer = plan.footer ∧ index.opened.layout.schemaEnd = plan.schemaEnd ∧
    index.opened.span.start = plan.footerStart ∧ index.opened.span.length = plan.footerLength

def MetadataWire (limits : Limits) (input : Input) (wire : KBytes) (plan : Assembly) : Prop :=
  ((wire.slice plan.footerStart plan.footerLength).toList =
      (wire.toList.drop plan.footerStart).take plan.footerLength ∧
    readZstdMixedValueFileFooterWith limits.body.schemaNameBytes limits.typed.many.file.ipc limits.typed.deltas
      (wire.slice plan.footerStart plan.footerLength) = .ok plan.footer) ∧
  ∃ size, readEnvelope limits.typed.many.file.ipc wire 8 = .ok (.metadata size) ∧
    (wire.slice 16 size).toList = (wire.toList.drop 16).take size ∧
    Stream.Mixed.Values.Zstd.Internal.readNormalizedSchema limits.body.schemaNameBytes limits.typed.many.file.ipc
      (wire.slice 16 size) = .ok (true, input.fields)

def UpdatesWire {limits : Limits} {wire : KBytes} (input : Input) (index : Index limits wire)
    (plan : Assembly) : Prop :=
  ∀ (n : Nat) (event : Values.Delta.Update), input.events[n]? = some event →
    ∃ update, index.updates[n]? = some update ∧
      plan.footer.dictionaries[n]? = some update.original.descriptor ∧ UpdateWire limits update event

def RecordsWire {limits : Limits} {wire : KBytes} (index : Index limits wire)
    (plan : Assembly) (batches : List Batch) : Prop :=
  ∀ (n : Nat) (batch : Batch), batches[n]? = some batch →
    ∃ record, index.recordIndex.records[n]? = some record ∧
      plan.footer.records[n]? = some record.original.descriptor ∧
      Stream.MessageWireUsing readZstdBatchMessage (Many.narrow limits.typed.many index.footer.fields.length)
        wire record.original.descriptor.offset (record.original.descriptor.metadataLength - 8)
        record.original.block.message ∧
      record.original.block.message.bodyLength = record.original.descriptor.bodyLength ∧
      record.original.block.message.kind = .record ∧
      Compressed.RecordIndex.Wire (Zstd.BodyWire (codec limits)) index.recordIndex record batch

def Readback (limits : Limits) (policy : Policy) (input : Input) (wire : KBytes) : Prop :=
  ∃ (plans : List RecordPlan) (work : Nat) (plan : Assembly) (index : Index limits wire)
    (bindings : List Binding) (batches : List Batch),
    prepare limits input = .ok (plans, work) ∧ assemble limits policy input plans work = .ok plan ∧
    plan.bytes = wire ∧ input.finalBindings = .ok bindings ∧ expectedRecords bindings input.records = .ok batches ∧
    Delta.readIndex limits wire = .ok index ∧ LayoutMatches index plan ∧
    index.footer.compressedBody = true ∧ index.footer.fields = input.fields ∧
    index.events = input.events ∧ index.observe = ⟨batches, none⟩

def emitChecked (limits : Limits) (policy : Policy) (input : Input) :
    Except Error {wire : KBytes // Readback limits policy input wire} := do
  match prepared : prepare limits input with
  | .error cause => throw cause
  | .ok (plans, work) =>
    match bound : input.finalBindings with
    | .error cause => throw (.planning (.binding cause))
    | .ok bindings =>
      match expanded : expectedRecords bindings input.records with
      | .error cause => throw (.planning (.shape cause))
      | .ok batches =>
        match assembled : assemble limits policy input plans work with
        | .error cause => throw cause
        | .ok plan =>
          match checked : Delta.readIndex limits plan.bytes with
          | .error cause => throw (.readback cause)
          | .ok index =>
            if exact : (index.footer = plan.footer ∧ index.opened.layout.schemaEnd = plan.schemaEnd ∧
                index.opened.span.start = plan.footerStart ∧ index.opened.span.length = plan.footerLength) ∧
                index.footer.compressedBody = true ∧ index.footer.fields = input.fields ∧
                index.events = input.events ∧ index.observe = ⟨batches, none⟩ then
              return ⟨plan.bytes, plans, work, plan, index, bindings, batches, prepared, assembled, rfl,
                bound, expanded, checked, exact⟩
            else throw .readbackMismatch

end Internal

/-- Write full bases, ordered dictionary appends and ordered records. All
record indices address the final dictionaries in dictionary-footer order. -/
def emit (limits : Limits) (policy : Policy) (input : Input) : Except Error KBytes :=
  (Internal.emitChecked limits policy input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta.Writer
