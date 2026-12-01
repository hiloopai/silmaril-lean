module

public import Init.Data.List.Sublist
public import Init.Data.UInt

@[expose] public section

namespace Silmaril.Formats.Tokenization
universe u

variable {Token : Type u}

/-- Strip the literal prefix, returning the untouched postfix on success. -/
def consumeLiteral (spelling input : List UInt8) : Option (List UInt8) :=
  if spelling.isPrefixOf input then some (input.drop spelling.length) else none

/-- Run a one-token consumer for each requested token, from left to right.
The first failure returns none. The empty token list returns the input. -/
def consumeList (consume : Token → List UInt8 → Option (List UInt8)) :
    List Token → List UInt8 → Option (List UInt8)
  | [], input => some input
  | token :: tokens, input => (consume token input).bind (consumeList consume tokens)

end Silmaril.Formats.Tokenization
