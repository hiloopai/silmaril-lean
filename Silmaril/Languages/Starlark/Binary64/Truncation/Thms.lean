module

public import Silmaril.Languages.Starlark.Binary64.Truncation.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Binary64.Truncation

public section

namespace Silmaril.Languages.Starlark.Binary64

theorem unitsTruncateTo_iff (units integer : Int) :
    UnitsTruncateTo units integer ↔ truncateUnits units = integer :=
  Proofs.Languages.Starlark.Binary64.unitsTruncateTo_iff units integer

/-- Exact truncation and nonfinite faults agree with the binary64 rules. -/
theorem truncatesInt_iff (bits : UInt64) (out : Except TruncationError Int) :
    TruncatesInt bits out ↔ truncateInt bits = out :=
  Proofs.Languages.Starlark.Binary64.truncatesInt_iff bits out

end Silmaril.Languages.Starlark.Binary64
