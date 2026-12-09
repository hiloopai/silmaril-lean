module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringWhitespace.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringCharacter.Scan

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists

theorem stringSpaceTests_iff_stringIsSpace (state : State) (text : String) (out : Outcome Value) :
    StringSpaceTests state text out ↔ .ok (.scalar (.bool (stringIsSpace text))) state = out :=
  stringScalarTests_iff_scanStringScalars (fun _ => iff_of_eq decide_eq_true_eq) state text out

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
