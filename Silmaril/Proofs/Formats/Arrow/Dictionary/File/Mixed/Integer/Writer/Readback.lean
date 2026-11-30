module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Integer.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Integer.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Integer.Writer.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Integer.Writer

open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.File.Mixed.Integer
open Silmaril.Formats.Arrow.Dictionary.File.Mixed.Integer.Writer
open Silmaril.Formats.Arrow.Dictionary.File.Mixed.Integer.Writer.Internal
open Silmaril.Formats.Arrow.Dictionary.File.Writer.Internal (AssemblyOf)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed (Batch)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Signed.Writer (RecordColumn)

theorem emit_readback {limits : File.Mixed.Integer.Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) : Readback limits input wire := by
  cases checked : emitChecked limits input with
  | error cause => simp [emit, checked, Except.map] at written
  | ok result =>
    simp [emit, checked, Except.map] at written
    subst wire
    exact result.property

theorem emit_roundtrip {limits : File.Mixed.Integer.Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ (plan : AssemblyOf IntegerMixedFileFooter) (index : Index limits wire) (batches : List Batch),
      plan.bytes = wire ∧ readIndex limits wire = .ok index ∧ LayoutMatches index plan ∧
      index.footer.fields = input.fields ∧ index.bases = input.bases ∧ reference input = some batches ∧
      batches.map (List.map Stream.Mixed.Signed.Writer.ObservedColumn.indices?) =
        input.records.map (List.map RecordColumn.indices?) ∧
      index.observe = ⟨batches, none⟩ ∧ ∀ n, index.readBatchAt n = .ok batches[n]? := by
  obtain ⟨_, plan, index, batches, _, _, bytes, expanded, parsed, layout, fields, bases, observed⟩ :=
    emit_readback written
  obtain ⟨typed, slots⟩ := Stream.Mixed.Integer.Writer.Internal.records_reference expanded
  have complete : index.observe.failure = none := by rw [observed]
  exact ⟨plan, index, batches, bytes, parsed, layout, fields, bases, typed, slots, observed,
    fun n => by simpa only [observed] using index.observe_indexed.2 complete n⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Integer.Writer
