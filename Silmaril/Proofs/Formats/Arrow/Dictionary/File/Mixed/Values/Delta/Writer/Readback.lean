module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Writer

open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta
open Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Writer
open Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Writer.Internal
open Silmaril.Formats.Arrow.Dictionary.File.Writer.Internal (AssemblyOf)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values (Batch)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer (RecordColumn)

theorem emit_readback {limits : File.Mixed.Values.Delta.Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) : Readback limits input wire := by
  cases checked : emitChecked limits input with
  | error cause => simp [emit, checked, Except.map] at written
  | ok result =>
    simp [emit, checked, Except.map] at written
    subst wire
    exact result.property

theorem emit_roundtrip {limits : File.Mixed.Values.Delta.Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ (plan : AssemblyOf MixedValueFileFooter) (index : Index limits wire) (batches : List Batch),
      plan.bytes = wire ∧ readIndex limits wire = .ok index ∧ LayoutMatches index plan ∧
      index.footer.fields = input.fields ∧ index.events = input.events ∧
      index.dictionaries = input.dictionaries ∧ reference input = some batches ∧
      batches.map (List.map Stream.Mixed.Values.Writer.ObservedColumn.indices?) =
        input.records.map (List.map RecordColumn.indices?) ∧
      index.observe = ⟨batches, none⟩ ∧ ∀ n, index.readBatchAt n = .ok batches[n]? := by
  obtain ⟨_, plan, index, _, batches, _, _, bytes, bound, expanded, parsed, layout, fields, events, observed⟩ :=
    emit_readback written
  obtain ⟨typed, slots⟩ := Stream.Mixed.Values.Writer.Internal.bound_records_reference expanded
  have referenceExact : reference input = some batches := by
    simpa [reference, bound, Except.toOption, Bind.bind, Option.bind] using typed
  have finalExact : index.dictionaries = input.dictionaries :=
    index.final.trans (congrArg replay events)
  have complete : index.observe.failure = none := by rw [observed]
  exact ⟨plan, index, batches, bytes, parsed, layout, fields, events, finalExact, referenceExact, slots, observed,
    fun n => by simpa only [observed] using index.observe_indexed.2 complete n⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Writer
