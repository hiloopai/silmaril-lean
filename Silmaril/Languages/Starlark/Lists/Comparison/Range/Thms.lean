module

public import Silmaril.Languages.Starlark.Lists.Comparison.Range.Defs
public import Silmaril.Languages.Starlark.Lists.Iteration.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.Comparison.Range

public section

namespace Silmaril.Languages.Starlark.Lists.RangeValue

/-- The size and the first two offsets determine the entire affine sequence. -/
theorem sequenceEquals_iff (left right : RangeValue) : left.sequenceEquals right = true ↔ left.SameSequence right :=
  Silmaril.Proofs.Languages.Starlark.Lists.Comparison.Range.sequenceEquals_iff left right

/-- The pointwise specification is exactly the order of the existing lazy cursor. -/
theorem sameSequence_iff_collect (left right : RangeValue) :
    left.SameSequence right ↔ (Iteration.Cursor.ofRange left).collect = (Iteration.Cursor.ofRange right).collect :=
  Silmaril.Proofs.Languages.Starlark.Lists.Comparison.Range.sameSequence_iff_collect left right

/-- This equality is a proof about the materialized observation, not an
instruction to materialize a range during comparison. -/
theorem sequenceEquals_iff_collect (left right : RangeValue) : left.sequenceEquals right = true ↔
    (Iteration.Cursor.ofRange left).collect = (Iteration.Cursor.ofRange right).collect :=
  (sequenceEquals_iff left right).trans (sameSequence_iff_collect left right)

end Silmaril.Languages.Starlark.Lists.RangeValue
