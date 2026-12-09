module

public import Silmaril.Formats.Parser.Event.Incremental.Thms

/-!
# A lexer with numbers that cross chunk boundaries

Decimal ASCII digits form a natural number, including leading zeros.
A period commits a pending number and a punctuation token. Any other
character commits the pending number and reports that character as an error.
EOF flushes a final number. No syntax or size limit is enforced here.
-/

@[expose] public section

namespace Silmaril.Formats.Parser.Event.Examples

inductive Token where
  | number (n : Nat)
  | period
  deriving DecidableEq

def pending : Option Nat → List Token
  | some n => [.number n]
  | none => []

def lexer : Machine (Option Nat) Char Token Char where
  init := none
  step acc c :=
    if c.isDigit then
      (.ok (some (10 * acc.getD 0 + (c.toNat - '0'.toNat))), [])
    else if c == '.' then
      (.ok none, pending acc ++ [.period])
    else
      (.error c, pending acc)
  finish acc := (.ok (), pending acc)

example : lexer.feed (.ok none) ['1'] = (.ok (some 1), []) := rfl

example : lexer.feed (.ok (some 1)) ['2', '.'] =
    (.ok none, [.number 12, .period]) := rfl

example : lexer.runChunks [['1'], [], ['2', '.'], ['3']] =
    (.ok (), [.number 12, .period, .number 3]) := rfl

example (rest : List Char) :
    lexer.run (['1', '.', '2', '!'] ++ rest) =
      (.error '!', [.number 1, .period, .number 2]) :=
  lexer.run_append_error (xs := ['1', '.', '2', '!']) rfl rest

example : lexer.parse? ['1', '.', '2', '!'] = none := rfl

end Silmaril.Formats.Parser.Event.Examples
