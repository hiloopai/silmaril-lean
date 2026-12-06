module

public import Silmaril.Languages.Starlark.Frontend.Lexer.Quoted.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Frontend.Quoted

public section

namespace Silmaril.Languages.Starlark.Frontend.Quoted

theorem octal_iff (cap : Nat) (input digits : List Char) : OctalRuns cap input digits ↔ takeOctal cap input = digits :=
  Proofs.Languages.Starlark.Frontend.Quoted.octal_iff cap input digits

/-- The bounded lookahead agrees with measuring the entire suffix in UTF-8 bytes. -/
theorem short_iff (width : Nat) (input : List Char) :
    short width input = true ↔ (input.map Char.utf8Size).sum < width :=
  Proofs.Languages.Starlark.Frontend.Quoted.short_iff width input

theorem escape_iff (input : List Char) (out : Except EscapeError (Option Char × List Char)) :
    Escapes input out ↔ escape input = out :=
  Proofs.Languages.Starlark.Frontend.Quoted.escape_iff input out

/-- A reached escape leaves a suffix no longer than its input. -/
theorem escape_rest_le {input rest : List Char} {emitted : Option Char}
    (read : Escapes input (.ok (emitted, rest))) : rest.length ≤ input.length :=
  Proofs.Languages.Starlark.Frontend.Quoted.rest_le read

theorem decode_iff (raw : Bool) (body : List Char) (out : Except EscapeError String) :
    Decodes raw body out ↔ decode raw body = out :=
  Proofs.Languages.Starlark.Frontend.Quoted.decode_iff raw body out

end Silmaril.Languages.Starlark.Frontend.Quoted
