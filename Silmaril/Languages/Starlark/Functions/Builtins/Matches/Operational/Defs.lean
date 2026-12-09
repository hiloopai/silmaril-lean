module

public import Silmaril.Languages.Starlark.Functions.Builtins.Matches.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.Matches

open Lists

/-- The language of a successfully prepared pattern, not a test on the
computed answer. Unanchored prefix and suffix handling are independent. -/
def Pattern.Accepts (p : Pattern) (chars : List Char) : Prop :=
  Accept.LinearRegex.Accepts p.last (Accept.LinearRegex.searchPieces p.first p.pieces) chars

inductive Calls (actual : Actual) (state : State) : Outcome Lists.Value → Prop where
  | argument {err : Error} : unpack actual = .error err → Calls actual state (.error err state)
  | rejected {p s : Array UInt8} {err : Error} : unpack actual = .ok (p, s) →
      prepare p s = .error err → Calls actual state (.error err state)
  | checked {p s : Array UInt8} {parsed : Pattern} {chars : List Char} {b : Bool} :
      unpack actual = .ok (p, s) → prepare p s = .ok (parsed, chars) →
      (b = true ↔ parsed.Accepts chars) → Calls actual state (.ok (.scalar (.bool b)) state)

end Silmaril.Languages.Starlark.Functions.Builtins.Matches
