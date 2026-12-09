module

public import Silmaril.Languages.Python.Core.Text.Defs

/-! # A single-line stock eval text profile

Admit a decimal integer, or identify the invalid semicolon between two
decimal integers. Horizontal whitespace is allowed around the tokens.
Other syntax is outside the checked profile.
-/

@[expose] public section

namespace Silmaril.Languages.Python.Core.EvalText

inductive Result where
  | integer (value : Nat)
  | invalidSemicolon (text : Text) (offset : Nat)
  deriving DecidableEq, Repr

/-- Stock eval strips leading spaces and tabs. Its one-based diagnostic
offset is relative to the stripped text. -/
def check (source : Text) : Option Result := do
  let points := source.points.dropWhile horizontal
  let (left, afterLeft) := points.span digit
  let value ← decimal? left
  let (space, tail) := afterLeft.span horizontal
  match tail with
  | [] => return .integer value
  | 59 :: afterSemicolon =>
    let (right, afterRight) := (afterSemicolon.dropWhile horizontal).span digit
    let _ ← decimal? right
    if afterRight.all horizontal then
      let text ← Text.ofPoints? points
      return .invalidSemicolon text (left.length + space.length + 1)
    else none
  | _ => none

where
  horizontal (point : UInt32) : Bool := point == 32 || point == 9

  digit (point : UInt32) : Bool := 48 ≤ point && point ≤ 57

  /-- CPython exempts at most 640 decimal digits from the configurable
  integer conversion limit. Exclude invalid leading zeros here. -/
  decimal? (points : List UInt32) : Option Nat := do
    let first :: rest := points | none
    if points.length > 640 || (first == 48 && rest.any (· != 48)) then
      none
    else
      some (points.foldl (fun number point => number * 10 + (point.toNat - 48)) 0)

end Silmaril.Languages.Python.Core.EvalText
