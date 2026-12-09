module

public import Std.Internal.Parsec.String
public import Silmaril.Machine.SQLite.Tokenizer.Defs

/-! Shared lexical helpers for the SQLite session parser.

These parsers deliberately keep the existing shell profile's boundaries: words
are read with `Silmaril.Machine.SQLite.Tokenizer.isWordStart` /
`isWordContinue`, then trailing SQLite-profile space is consumed.
-/

@[expose] public section

namespace SqliteSession.Lex

open Silmaril.Machine.SQLite.Tokenizer (isSpace isWordStart isWordContinue)
open Std.Internal.Parsec Std.Internal.Parsec.String

public def spaces : Parser Unit := discard (many (satisfy isSpace))

public def symbol (c : Char) : Parser Unit := skipChar c *> spaces

public def word : Parser String := do
  let first ← satisfy isWordStart
  let rest ← manyChars (satisfy isWordContinue)
  spaces
  return String.singleton first ++ rest

public def kw (name : String) : Parser Unit := attempt do
  unless (← word).toLower == name do fail s!"expected {name}"

public def accept (name : String) : Parser Bool :=
  (kw name *> pure true) <|> pure false

public def quoted (q : Char) : Parser String := do
  skipChar q
  let text ← manyChars (attempt (skipChar q *> pchar q) <|> satisfy (· != q))
  symbol q
  return text

end SqliteSession.Lex
