module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.Writer.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Writer

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Writer (ColumnValues)
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.File.Mixed
open Silmaril.Formats.Arrow.Dictionary.File.Mixed.Writer
open Silmaril.Formats.Arrow.Dictionary.File.Mixed.Writer.Internal
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8 (Batch)
open Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Utf8.Writer (RecordColumn originalPhysical)

theorem emit_readback {limits : File.Mixed.Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) : Readback limits input wire := by
  cases checked : emitChecked limits input with
  | error cause => simp [emit, checked, Except.map] at written
  | ok result =>
    simp [emit, checked, Except.map] at written
    subst wire
    exact result.property

theorem emit_roundtrip {limits : File.Mixed.Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ (index : Index limits wire) (batches : List Batch),
      readIndex limits wire = .ok index ∧ index.footer.fields = input.fields ∧ index.bases = input.bases ∧
      reference input = some batches ∧
      batches.map (List.map originalPhysical) =
        input.records.map (List.map (ColumnValues.observe ∘ RecordColumn.physical)) ∧
      index.observe = ⟨batches, none⟩ ∧ ∀ n, index.readBatchAt n = .ok batches[n]? := by
  obtain ⟨_, index, batches, _, _, expanded, parsed, _, fields, bases, observed⟩ := emit_readback written
  obtain ⟨typed, physical⟩ := Stream.Mixed.Utf8.Writer.Internal.records_reference expanded
  have complete : index.observe.failure = none := by rw [observed]
  exact ⟨index, batches, parsed, fields, bases, typed, physical, observed,
    fun n => by simpa only [observed] using index.observe_indexed.2 complete n⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Writer
