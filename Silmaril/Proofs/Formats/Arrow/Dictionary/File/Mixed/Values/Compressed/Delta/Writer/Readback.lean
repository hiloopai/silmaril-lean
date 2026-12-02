module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta.Thms
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Thms
import Silmaril.Formats.Arrow.Dictionary.File.Thms
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta.Writer

open Silmaril.Formats.Arrow.Dictionary
open File.Mixed.Values.Compressed (ExpandSound BodyRelation)
open File.Mixed.Values.Compressed.Delta (Index)
open File.Mixed.Values.Compressed.Delta.Writer
open File.Mixed.Values.Compressed.Writer (Assembly)
open File.Mixed.Values.Delta (replay)
open File.Mixed.Values.Delta.Writer (Input reference)
open Stream.Mixed.Values (Batch)
open Stream.Mixed.Signed.Writer (RecordColumn)

variable {α β ε κ ζ : Type} [DecidableEq ε] {profile : Profile α β ε κ ζ}
  {assemble : Assemble ζ} {input : Input} {wire : KBytes}

theorem emit_readback
    (written : emit profile assemble input = .ok wire) : Readback profile assemble input wire := by
  cases checked : emitChecked profile assemble input with
  | error cause => simp [emit, checked, Except.map] at written
  | ok result =>
    simp [emit, checked, Except.map] at written
    subst wire
    exact result.property

theorem emit_roundtrip
    {bodyWire : BodyRelation α β} (sound : ExpandSound profile.decoder bodyWire)
    (written : emit profile assemble input = .ok wire) :
    ∃ (plan : Assembly) (index : Index profile.decoder profile.typed wire) (batches : List Batch),
      plan.bytes = wire ∧ profile.readIndex wire = .ok index ∧ LayoutMatches index plan ∧
      index.footer.compressedBody = true ∧ index.footer.fields = input.fields ∧ index.events = input.events ∧
      index.dictionaries = input.dictionaries ∧ MetadataWire profile.decoder profile.typed input wire plan ∧
      UpdatesWire input index bodyWire plan ∧
      reference input = some batches ∧
      batches.map (List.map Stream.Mixed.Values.Writer.ObservedColumn.indices?) =
        input.records.map (List.map RecordColumn.indices?) ∧
      index.observe = ⟨batches, none⟩ ∧ (∀ n, index.readBatchAt n = .ok batches[n]?) ∧
      RecordsWire index bodyWire plan batches := by
  obtain ⟨_, _, plan, index, _, batches, _, _, bytes, bound, expanded, parsed, layout, feature, fields,
    events, observed⟩ := emit_readback written
  obtain ⟨typed, slots⟩ := Stream.Mixed.Values.Writer.Internal.bound_records_reference expanded
  have referenceExact : reference input = some batches := by
    simpa [reference, bound, Except.toOption, Bind.bind, Option.bind] using typed
  have finalExact : index.dictionaries = input.dictionaries :=
    index.final.trans (congrArg replay events)
  have complete : index.observe.failure = none := by rw [observed]
  have indexed : ∀ n, index.readBatchAt n = .ok batches[n]? :=
    fun n => by
      have agreement := File.Internal.observePrefix_indexed index.recordIndex.readRecord index.recordIndex.records
      have selected : index.readBatchAt n = .ok index.observe.batches[n]? := agreement.2.1 complete n
      simpa only [observed] using selected
  have footerWire := And.intro index.opened.span.bytes_exact index.opened.footerRead
  rw [show index.opened.footer = plan.footer from layout.1, layout.2.2.1, layout.2.2.2] at footerWire
  have schemaWire := File.Mixed.Values.Compressed.schema_exactUsing index.opened
  rw [show index.opened.footer.compressedBody = true from feature,
    show index.opened.footer.fields = input.fields from fields] at schemaWire
  have updates : UpdatesWire input index bodyWire plan := by
    intro n event selected
    obtain ⟨update, atPlan, atFooter, physical⟩ :=
      File.Mixed.Values.Compressed.Delta.update_exact sound index (events.symm ▸ selected)
    have descriptor := congrArg (fun footer : Lz4MixedValueFileFooter => footer.dictionaries[n]?) layout.1
    exact ⟨update, atPlan, descriptor.symm.trans atFooter, physical⟩
  refine ⟨plan, index, batches, bytes, parsed, layout, feature, fields, events, finalExact,
    ⟨footerWire, schemaWire⟩, updates, referenceExact, slots, observed, indexed, ?_⟩
  intro n batch selected
  obtain ⟨record, atPlan, atFooter, physical, bodyLength, kind, body⟩ :=
    File.Mixed.Values.Compressed.Delta.readBatchAt_exact sound index ((indexed n).trans (congrArg Except.ok selected))
  have descriptor := congrArg (fun footer : Lz4MixedValueFileFooter => footer.records[n]?) layout.1
  exact ⟨record, atPlan, descriptor.symm.trans atFooter, physical, bodyLength, kind, body⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta.Writer
