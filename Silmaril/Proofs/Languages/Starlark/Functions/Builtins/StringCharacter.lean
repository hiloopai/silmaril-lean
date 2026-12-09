module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringCharacter.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringCharacter.Scan
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringCharacter.Unicode

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists

theorem scalarHasCharacterClass_iff (kind : StringCharacterClass) (c : Char) :
    scalarHasCharacterClass kind c = true ↔ HasCharacterClass kind c := by
  cases kind <;>
    simp [scalarHasCharacterClass, HasCharacterClass, unicodeLetter_contains, unicodeDecimalDigit_contains]

theorem stringCharacterTests_iff_stringHasCharacterClass (kind : StringCharacterClass)
    (state : State) (text : String) (out : Outcome Value) :
    StringCharacterTests kind state text out ↔ .ok (.scalar (.bool (stringHasCharacterClass kind text))) state = out :=
  stringScalarTests_iff_scanStringScalars (scalarHasCharacterClass_iff kind) state text out

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
