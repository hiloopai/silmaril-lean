module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringCharacter.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringCharacter.Scan.Operational.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists (StringCharacterClass)

def HasCharacterClass (kind : StringCharacterClass) (c : Char) : Prop :=
  match kind with
  | .alpha => unicodeLetterRanges.Covers c.toNat
  | .digit => unicodeDecimalDigitRanges.Covers c.toNat
  | .alnum => unicodeLetterRanges.Covers c.toNat ∨ unicodeDecimalDigitRanges.Covers c.toNat

abbrev StringCharacterTests (kind : StringCharacterClass) :=
  StringScalarTests (HasCharacterClass kind)

end Silmaril.Languages.Starlark.Functions.Builtins
