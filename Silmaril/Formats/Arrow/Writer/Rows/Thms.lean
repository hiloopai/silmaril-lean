module

public import Silmaril.Formats.Arrow.Writer.Rows.Defs
import Silmaril.Proofs.Formats.Arrow.Writer.Rows.Correctness

public section

namespace Silmaril.Formats.Arrow.Writer

/-- Successful packing preserves all declared fields and nullable rows. -/
theorem packRows_exact {fields : List Field} {rows : List Row} {batch : BatchInput}
    (written : packRows fields rows = .ok batch) :
    batch.fields = fields ∧ batch.observe = rows :=
  Proofs.Formats.Arrow.Writer.packRows_exact written

end Silmaril.Formats.Arrow.Writer
