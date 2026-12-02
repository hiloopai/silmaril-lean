module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Writer.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Writer

open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4
open Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Writer
open Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Writer.Internal
open Stream.Mixed.Values (Batch)
open Stream.Mixed.Values.Lz4.Writer (Policy)
open Stream.Mixed.Signed.Writer (RecordColumn)
open File.Mixed.Values.Writer (Input reference)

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
      plan.bytes = wire ∧ readIndex limits wire = .ok index ∧ LayoutMatches index plan ∧
      index.footer.compressedBody = true ∧ index.footer.fields = input.fields ∧ index.bases = input.bases ∧
      reference input = some batches ∧
      batches.map (List.map Stream.Mixed.Values.Writer.ObservedColumn.indices?) =
        input.records.map (List.map RecordColumn.indices?) ∧
      index.observe = ⟨batches, none⟩ ∧
      (∀ n, index.readBatchAt n = .ok batches[n]?) ∧
      ∀ (n : Nat) (batch : Batch), batches[n]? = some batch →
        ∃ record, index.records[n]? = some record ∧ index.footer.records[n]? = some record.original.descriptor ∧
          RecordWire index record batch := by
  obtain ⟨_, _, plan, index, batches, _, _, bytes, expanded, parsed, layout, feature, fields, bases, observed⟩ :=
    emit_readback written
  obtain ⟨typed, slots⟩ := Stream.Mixed.Values.Writer.Internal.records_reference expanded
  have complete : index.observe.failure = none := by rw [observed]
  have selected : ∀ n, index.readBatchAt n = .ok batches[n]? :=
    fun n => by simpa only [observed] using index.observe_indexed.2 complete n
  exact ⟨plan, index, batches, bytes, parsed, layout, feature, fields, bases, typed, slots, observed,
    selected, fun n _ atOrdinal => index.readBatchAt_exact ((selected n).trans (congrArg Except.ok atOrdinal))⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Writer
