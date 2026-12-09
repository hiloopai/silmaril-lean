module

public import Silmaril.Formats.Arrow.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.Writer.Extent

public section

namespace Silmaril.Formats.Arrow.Writer

/-- The preflight body measurement includes the padding of every
    ordered buffer and is exact for successful physical emission. -/
theorem emitBatch_bodySize {limits : ObservationLimits} {input : BatchInput}
    {frame : BatchFrame input.fields} (written : emitBatch limits input = .ok frame) :
    frame.body.len = input.bodySize :=
  Proofs.Formats.Arrow.Writer.emitBatch_bodySize written

end Silmaril.Formats.Arrow.Writer
