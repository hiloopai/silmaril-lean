module

public import Silmaril.Formats.Arrow.Dictionary.File.Many.Writer.Defs
import Silmaril.Formats.Arrow.Dictionary.File.Many.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Writer.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.File.Many.Writer

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.File.Many
open Silmaril.Formats.Arrow.Dictionary.File.Many.Writer
open Silmaril.Formats.Arrow.Dictionary.File.Many.Writer.Internal

theorem emit_roundtrip {limits : File.Many.Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ (index : Index limits wire) (batches : List Stream.Many.Batch),
      readIndex limits wire = .ok index ∧
      index.footer.fields = input.fields ∧ index.bases = input.bases ∧
      reference input = some batches ∧ index.observe = ⟨batches, none⟩ ∧
      ∀ n, index.readBatchAt n = .ok batches[n]? := by
  cases checked : emitChecked limits input with
  | error cause => simp [emit, checked, Except.map] at written
  | ok result =>
    simp [emit, checked, Except.map] at written
    subst wire
    obtain ⟨batches, index, expanded, read, fields, bases, observed⟩ := result.property
    have complete : index.observe.failure = none := by rw [observed]
    refine ⟨index, batches, read, fields, bases, Stream.Many.Writer.Internal.records_reference expanded,
      observed, fun n => ?_⟩
    simpa only [observed] using index.observe_indexed.2 complete n

end Silmaril.Proofs.Formats.Arrow.Dictionary.File.Many.Writer
