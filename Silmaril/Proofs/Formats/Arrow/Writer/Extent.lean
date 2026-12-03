module

public import Silmaril.Formats.Arrow.Writer.Defs
import all Silmaril.Proofs.Formats.Arrow.Writer.RoundTrip

public section

namespace Silmaril.Proofs.Formats.Arrow.Writer

open Silmaril.Formats.Arrow Silmaril.Formats.Arrow.Writer

theorem emitBatch_bodySize {limits : ObservationLimits} {input : BatchInput}
    {frame : BatchFrame input.fields} (written : emitBatch limits input = .ok frame) :
    frame.body.len = input.bodySize := by
  cases checked : checkInput limits input with
  | error error => simp [emitBatch, checked, Bind.bind, Except.bind] at written
  | ok _ =>
    simp only [emitBatch, checked, Bind.bind, Except.bind, validateBatch] at written
    split at written
    · cases written
      exact packedSize input
    · cases written

end Silmaril.Proofs.Formats.Arrow.Writer
