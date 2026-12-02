module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Writer.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Writer.Defs

/-! Shared planning and public readback for typed indexed compressed appends. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta.Writer

open Stream.Mixed.Values (Batch)
open Stream.Mixed.Signed.Writer.Internal (RecordPlan)
open Stream.Mixed.Values.Writer.Internal (Binding)
open Values.Delta.Writer (Input)
open Values.Delta.Writer.Internal (prepareWithWork expectedRecords)
open Compressed.Writer (Assembly)
open Compressed.Delta (Index UpdateWire)

abbrev Assemble (ε : Type) := Input → List RecordPlan → Nat → Except ε Assembly

/-- Logical planning may charge padded uncompressed bytes. The assembler
enforces the original dictionary cap using measured physical bodies. -/
def planningLimits (typed : Values.Delta.Limits) (logical : Stream.Mixed.Values.Limits)
    (expanded : Nat) : Values.Delta.Limits :=
  { typed with many := { typed.many with
    file := logical.stream
    dictionaryBytes := typed.many.dictionaryBytes + expanded } }

structure Profile (α β ε κ ζ : Type) where
  decoder : Compressed.Profile α β ε
  typed : Values.Delta.Limits
  logical : Values.Delta.Limits
  readIndex : (wire : KBytes) → Except κ (Index decoder typed wire)
  planningError : Values.Delta.Writer.Error → ζ
  readbackError : κ → ζ
  mismatch : ζ

variable {α β ε κ ζ : Type}

def prepare (profile : Profile α β ε κ ζ) (input : Input) : Except ζ (List RecordPlan × Nat) :=
  (prepareWithWork profile.logical input).mapError profile.planningError

def LayoutMatches {decoder : Compressed.Profile α β ε} {typed : Values.Delta.Limits} {wire : KBytes}
    (index : Index decoder typed wire) (plan : Assembly) : Prop :=
  index.footer = plan.footer ∧ index.opened.layout.schemaEnd = plan.schemaEnd ∧
    index.opened.span.start = plan.footerStart ∧ index.opened.span.length = plan.footerLength

def MetadataWire (decoder : Compressed.Profile α β ε) (typed : Values.Delta.Limits) (input : Input) (wire : KBytes) (plan : Assembly) : Prop :=
  ((wire.slice plan.footerStart plan.footerLength).toList =
      (wire.toList.drop plan.footerStart).take plan.footerLength ∧
    decoder.footer typed.many.file.ipc
      (wire.slice plan.footerStart plan.footerLength) = .ok plan.footer) ∧
  ∃ size, readEnvelope typed.many.file.ipc wire 8 = .ok (.metadata size) ∧
    (wire.slice 16 size).toList = (wire.toList.drop 16).take size ∧
    decoder.schema typed.many.file.ipc
      (wire.slice 16 size) = .ok (true, input.fields)

def UpdatesWire {decoder : Compressed.Profile α β ε} {typed : Values.Delta.Limits} {wire : KBytes}
    (input : Input) (index : Index decoder typed wire)
    (bodyWire : Compressed.BodyRelation α β) (plan : Assembly) : Prop :=
  ∀ (n : Nat) (event : Values.Delta.Update), input.events[n]? = some event →
    ∃ update, index.updates[n]? = some update ∧
      plan.footer.dictionaries[n]? = some update.original.descriptor ∧ UpdateWire decoder bodyWire update event

def RecordsWire {decoder : Compressed.Profile α β ε} {typed : Values.Delta.Limits} {wire : KBytes}
    (index : Index decoder typed wire)
    (bodyWire : Compressed.BodyRelation α β) (plan : Assembly) (batches : List Batch) : Prop :=
  ∀ (n : Nat) (batch : Batch), batches[n]? = some batch →
    ∃ record, index.recordIndex.records[n]? = some record ∧
      plan.footer.records[n]? = some record.original.descriptor ∧
      Stream.MessageWireUsing decoder.parse (Many.narrow typed.many index.footer.fields.length)
        wire record.original.descriptor.offset (record.original.descriptor.metadataLength - 8)
        record.original.block.message ∧
      record.original.block.message.bodyLength = record.original.descriptor.bodyLength ∧
      record.original.block.message.kind = .record ∧
      Compressed.RecordIndex.Wire bodyWire index.recordIndex record batch

def Readback (profile : Profile α β ε κ ζ) (assemble : Assemble ζ) (input : Input) (wire : KBytes) : Prop :=
  ∃ (plans : List RecordPlan) (work : Nat) (plan : Assembly) (index : Index profile.decoder profile.typed wire)
    (bindings : List Binding) (batches : List Batch),
    prepare profile input = .ok (plans, work) ∧ assemble input plans work = .ok plan ∧
    plan.bytes = wire ∧ input.finalBindings = .ok bindings ∧ expectedRecords bindings input.records = .ok batches ∧
    profile.readIndex wire = .ok index ∧ LayoutMatches index plan ∧
    index.footer.compressedBody = true ∧ index.footer.fields = input.fields ∧
    index.events = input.events ∧ index.observe = ⟨batches, none⟩

def emitChecked [DecidableEq ε] (profile : Profile α β ε κ ζ) (assemble : Assemble ζ) (input : Input) :
    Except ζ {wire : KBytes // Readback profile assemble input wire} := do
  match prepared : prepare profile input with
  | .error cause => throw cause
  | .ok (plans, work) =>
    match bound : input.finalBindings with
    | .error cause => throw (profile.planningError (.binding cause))
    | .ok bindings =>
      match expanded : expectedRecords bindings input.records with
      | .error cause => throw (profile.planningError (.shape cause))
      | .ok batches =>
        match assembled : assemble input plans work with
        | .error cause => throw cause
        | .ok plan =>
          match checked : profile.readIndex plan.bytes with
          | .error cause => throw (profile.readbackError cause)
          | .ok index =>
            if exact : (index.footer = plan.footer ∧ index.opened.layout.schemaEnd = plan.schemaEnd ∧
                index.opened.span.start = plan.footerStart ∧ index.opened.span.length = plan.footerLength) ∧
                index.footer.compressedBody = true ∧ index.footer.fields = input.fields ∧
                index.events = input.events ∧ index.observe = ⟨batches, none⟩ then
              return ⟨plan.bytes, plans, work, plan, index, bindings, batches, prepared, assembled, rfl,
                bound, expanded, checked, exact⟩
            else throw profile.mismatch

def emit [DecidableEq ε] (profile : Profile α β ε κ ζ) (assemble : Assemble ζ) (input : Input) : Except ζ KBytes :=
  (emitChecked profile assemble input).map Subtype.val

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta.Writer
