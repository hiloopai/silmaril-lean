module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringCharacter.Scan.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringCharacter.Unicode.Tables
public import Silmaril.Languages.Starlark.Lists.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists (StringCharacterClass)

def scalarHasCharacterClass (kind : StringCharacterClass) (c : Char) : Bool :=
  match kind with
  | .alpha => unicodeLetterRanges.contains c.toNat
  | .digit => unicodeDecimalDigitRanges.contains c.toNat
  | .alnum => unicodeLetterRanges.contains c.toNat || unicodeDecimalDigitRanges.contains c.toNat

def stringHasCharacterClass (kind : StringCharacterClass) (text : String) : Bool :=
  scanStringScalars (scalarHasCharacterClass kind) text

end Silmaril.Languages.Starlark.Functions.Builtins
