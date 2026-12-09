module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringCharacter.Unicode.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringCharacter.Unicode

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

theorem scalarRanges_contains_iff_covers {ranges : ScalarRanges} {lower upper : Nat}
    (wf : ranges.WellFormed lower upper) (code : Nat) :
    ranges.contains code = true ↔ ranges.Covers code :=
  Proofs.Languages.Starlark.Functions.Builtins.contains_iff_covers wf code

end Silmaril.Languages.Starlark.Functions.Builtins
