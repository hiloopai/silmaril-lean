module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta.Writer

open Silmaril.Formats.Arrow.Dictionary
open File.Mixed.Values.Zstd.Delta (Limits Index)
open File.Mixed.Values.Zstd.Delta.Writer (emit)
open File.Mixed.Values.Zstd.Delta.Writer.Internal
  (Readback emitChecked LayoutMatches MetadataWire UpdatesWire RecordsWire)
open File.Mixed.Values.Zstd.Writer.Internal (Assembly)
open File.Mixed.Values.Delta (replay)
open File.Mixed.Values.Delta.Writer (Input reference)
open Stream.Mixed.Values (Batch)
open Stream.Mixed.Values.Zstd.Writer (Policy)
open Stream.Mixed.Signed.Writer (RecordColumn)

theorem emit_readback {limits : Limits} {policy : Policy} {input : Input} {wire : KBytes}
    (written : emit limits policy input = .ok wire) : Readback limits policy input wire := by
  cases checked : emitChecked limits policy input with
  | error cause => simp [emit, checked, Except.map] at written
  | ok result =>
    simp [emit, checked, Except.map] at written
    subst wire
    exact result.property

theorem emit_roundtrip {limits : Limits} {policy : Policy} {input : Input} {wire : KBytes}
    (written : emit limits policy input = .ok wire) :
    ∃ (plan : Assembly) (index : Index limits wire) (batches : List Batch),
      plan.bytes = wire ∧ File.Mixed.Values.Zstd.Delta.readIndex limits wire = .ok index ∧ LayoutMatches index plan ∧
      index.footer.compressedBody = true ∧ index.footer.fields = input.fields ∧ index.events = input.events ∧
      index.dictionaries = input.dictionaries ∧ MetadataWire limits input wire plan ∧ UpdatesWire input index plan ∧
      reference input = some batches ∧
      batches.map (List.map Stream.Mixed.Values.Writer.ObservedColumn.indices?) =
        input.records.map (List.map RecordColumn.indices?) ∧
      index.observe = ⟨batches, none⟩ ∧ (∀ n, index.readBatchAt n = .ok batches[n]?) ∧
      RecordsWire index plan batches := by
  obtain ⟨_, _, plan, index, _, batches, _, _, bytes, bound, expanded, parsed, layout, feature, fields,
    events, observed⟩ := emit_readback written
  obtain ⟨typed, slots⟩ := Stream.Mixed.Values.Writer.Internal.bound_records_reference expanded
  have referenceExact : reference input = some batches := by
    simpa [reference, bound, Except.toOption, Bind.bind, Option.bind] using typed
  have finalExact : index.dictionaries = input.dictionaries :=
    index.final.trans (congrArg replay events)
  have complete : index.observe.failure = none := by rw [observed]
  have indexed : ∀ n, index.readBatchAt n = .ok batches[n]? :=
    fun n => by simpa only [observed] using index.observe_indexed.2 complete n
  have footerWire := index.footer_exact
  rw [layout.1, layout.2.2.1, layout.2.2.2] at footerWire
  have schemaWire := index.schema_exact
  rw [feature, fields] at schemaWire
  have updates : UpdatesWire input index plan := by
    intro n event selected
    obtain ⟨update, atPlan, atFooter, physical⟩ := index.update_exact (events.symm ▸ selected)
    have descriptor := congrArg (fun footer : Lz4MixedValueFileFooter => footer.dictionaries[n]?) layout.1
    exact ⟨update, atPlan, descriptor.symm.trans atFooter, physical⟩
  refine ⟨plan, index, batches, bytes, parsed, layout, feature, fields, events, finalExact,
    ⟨footerWire, schemaWire⟩, updates, referenceExact, slots, observed, indexed, ?_⟩
  intro n batch selected
  obtain ⟨record, atPlan, atFooter, physical, bodyLength, kind, body⟩ :=
    index.readBatchAt_exact ((indexed n).trans (congrArg Except.ok selected))
  have descriptor := congrArg (fun footer : Lz4MixedValueFileFooter => footer.records[n]?) layout.1
  exact ⟨record, atPlan, descriptor.symm.trans atFooter, physical, bodyLength, kind, body⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta.Writer
