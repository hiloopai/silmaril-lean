module

import Silmaril.Wasm.Wax.Full.Lex.Defs
meta import Silmaril.Wasm.Wax.Full.Lex.Defs

/-! # Wax lexer tests

Regression checks for `Silmaril.Wasm.Wax.Full.lex`, at the lexical level. Where the released
`wax` 0.3.0 binary reaches the same lexical error (it lexes lazily, so an earlier syntax error
can hide one), it reports the same message at the same byte offset.
-/

namespace Silmaril.Wasm.Wax.Full.LexTests

open Silmaril.Wasm.Wax.Full

/-- The tokens of a source, without the final `eof`; `none` on a lexical error. -/
def toks (s : String) : Option (List Token) :=
  match lexString s with
  | .ok ts => some ((ts.toList.map (·.tok)).filter (· != .eof))
  | .error _ => none

/-- The tokens of a byte source. -/
def toksB (b : List UInt8) : Option (List Token) :=
  match lex b.toByteArray with
  | .ok ts => some ((ts.toList.map (·.tok)).filter (· != .eof))
  | .error _ => none

/-- The error message and byte offset of a rejected source. -/
def err (s : String) : Option (String × Nat) :=
  match lexString s with
  | .ok _ => none
  | .error e => some (e.message, e.loc.start)

/-- The error message of a rejected byte source. -/
def errB (b : List UInt8) : Option String :=
  match lex b.toByteArray with
  | .ok _ => none
  | .error e => some e.message

/-- Token spans of a source. -/
def spans (s : String) : Option (List (Nat × Nat)) :=
  match lexString s with
  | .ok ts => some (ts.toList.map fun t => (t.loc.start, t.loc.stop))
  | .error _ => none

/-! ## Fixed-token inventory

The upstream `token_rec` has one fixed spelling for every punctuation and keyword token. Keep
the complete inventory in one guard so adding a token or changing longest-match precedence cannot
silently leave an untested spelling. The differential suite checks these tokens in context too,
but its parse oracle is inconclusive when a later grammar error hides the lexer result.
-/

def fixedInventory : String × List Token :=
  let xs := Lex.fixedTokens
  (" ".intercalate (xs.map (·.1)), xs.map (·.2))

#guard toks fixedInventory.1 == some fixedInventory.2

-- These sources are syntactically incomplete or non-associative, but the lexer still has a
-- determinate result. The differential harness therefore treats parser-only oracle errors as
-- unconstrained in `lex` mode and checks these cases here at the lexical boundary.
#guard toks "fn f( {" == some [.fn, .ident "f", .lparen, .lbrace]
#guard toks "a < b < c" == some [.ident "a", .lt, .ident "b", .lt, .ident "c"]

-- Keywords win ties with identifiers; longer identifiers win.
#guard toks "br_if br_if_x br_on_cast_fail try_legacy nullx" ==
  some [.brIf, .ident "br_if_x", .brOnCastFail, .tryLegacy, .ident "nullx"]
#guard toks "_ _a __ a'b" == some [.underscore, .ident "_a", .ident "__", .ident "a'b"]
-- Longest punctuation.
#guard toks "/s= >>u= >>s <=u >=s :: := .. ++ %u= /" ==
  some [.slashsequal, .shruequal, .shrs, .leu, .ges, .coloncolon, .colonequal, .dotdot,
    .plusplus, .percentuequal, .slash]
-- `%` alone and `>>` alone are not tokens.
#guard err "%" == some ("Unexpected character '%'.", 0)
#guard toks ">>" == some [.gt, .gt]
-- Numbers.
#guard toks "0x1p3 1.e5 1e 1_000 0x_1 nan:0x1 nan inf 1.5 0x1.8p-2 1e+5" ==
  some [.float "0x1p3", .float "1.e5", .int "1", .ident "e", .int "1_000", .int "0",
    .ident "x_1", .float "nan:0x1", .nan, .inf, .float "1.5", .float "0x1.8p-2", .float "1e+5"]
#guard toks "1__0" == some [.int "1", .ident "__0"]
-- Characters versus labels.
#guard toks "'a' 'a" == some [.char 'a', .quote, .ident "a"]
#guard toks "'\\n' '\\'' '\\u{1F600}' '\\x41' '😀'" ==
  some [.char '\n', .char '\'', .char '😀', .char 'A', .char '😀']
-- `"` is excluded from character literals: this is a quote, then an unterminated string.
#guard err "'\"'" == some ("Malformed string.", 3)
#guard err "'\\x80'" == some ("Invalid Unicode character.", 0)
#guard err "'\\u{D800}'" == some ("Malformed Unicode escape.", 0)
-- Strings and escapes.
#guard toks "\"a\\t\\x00\\xff\\u{e9}\\u{1_F600}\"" ==
  some [.string [97, 9, 0, 255, 0xc3, 0xa9, 0xf0, 0x9f, 0x98, 0x80]]
#guard err "\"\\q\"" == some ("Malformed string.", 1)
#guard err "\"abc" == some ("Malformed string.", 4)
#guard err "\"a\nb\"" == some ("Malformed string.", 2)
#guard err "\"\\u{110000}\"" == some ("Malformed Unicode escape.", 1)
#guard err "\"\\u{FFFFFFFFFFFFFFFFFFFF}\"" == some ("Malformed Unicode escape.", 1)
-- Comments: nested block comments, line comments ending at a newline or the end.
#guard toks "a /* x /* y */ z */ b // c\r\nd // e" ==
  some [.ident "a", .ident "b", .ident "d"]
#guard toks "/*/ */a" == some [.ident "a"]
#guard err "/* /* */" == some ("Malformed comment.", 8)
-- Identifiers are revalidated against XID: U+0301 may continue but not start one.
#guard toks "é á x\u0301" == some [.ident "é", .ident "á", .ident "x\u0301"]
#guard err "\u0301" == some ("Unexpected character '\u0301'.", 0)
#guard err "a😀" == some ("Unexpected character '😀'.", 1)
-- Spans are byte offsets.
#guard spans "é  fn" == some [(0, 2), (4, 6), (6, 6)]

-- Strict UTF-8, as sedlex decodes it.
#guard toksB [0x2f, 0x2f, 0xf4, 0x8f, 0xbf, 0xbf] == some []
#guard toksB [0x2f, 0x2f, 0x00] == some []
#guard errB [0x2f, 0x2f, 0xc0, 0xaf] == some "Input file contains malformed UTF-8 byte sequences"
#guard errB [0x2f, 0x2f, 0xe0, 0x80, 0xaf] == some Utf8.malformed
#guard errB [0x2f, 0x2f, 0xf0, 0x80, 0x80, 0xaf] == some Utf8.malformed
#guard errB [0x2f, 0x2f, 0xed, 0xa0, 0x80] == some Utf8.malformed
#guard errB [0x2f, 0x2f, 0xf4, 0x90, 0x80, 0x80] == some Utf8.malformed
#guard errB [0x2f, 0x2f, 0xe2, 0x82] == some Utf8.malformed
#guard errB [0x2f, 0x2f, 0x80] == some Utf8.malformed
-- A byte-order mark decodes, and the lexer then rejects U+FEFF.
#guard errB [0xef, 0xbb, 0xbf, 0x66, 0x6e] == some "Unexpected character '\uFEFF'."
-- A NUL outside a comment is an unexpected character.
#guard err "a\u0000" == some ("Unexpected character '\u0000'.", 1)

end Silmaril.Wasm.Wax.Full.LexTests
