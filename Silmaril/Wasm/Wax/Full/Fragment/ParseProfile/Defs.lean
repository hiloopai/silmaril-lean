module

public import Silmaril.Wasm.Wax.Full.Fragment.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Lex.Defs
public import Silmaril.Wasm.Wax.Lex.Defs

@[expose] public section

/-! # The legacy-parser law on a canonical token profile: definitions

`ParserAgreesOn s` (`Fragment.Parse.Defs`) relates the independent legacy fragment parser
`Wax.parseString` to the full parser and the retraction. Its universal form is stated but
not proved. This module fixes an explicit **shared syntax profile** on which the law is
decomposed into a lexing part and a grammar part:

* **The profile:** canonically spelled token lists `spell ts`. Each token is followed by
  one space. The token kinds are restricted to:
  - keywords and punctuation: the 113 fixed spellings, which the two lexers share exactly;
  - ASCII identifiers that are not keywords.

  No numeric, character or string literals, comments, or non-ASCII text are included.
  `InProfile ts` adds one restriction: no two consecutive quote tokens. `' '` is a
  character literal for both lexers, so the spelling of two quotes would not re-lex as two
  tokens.
* **Lexing (proved in `Thms`):** both lexers accept `spell ts` and produce token streams
  of the given kinds. The full stream is the fragment stream under the token translation
  `translate`.
* **Grammar (a separate obligation, `TokenGrammarAgrees`):** on those token streams, the
  two parsers agree through the retraction. On the profile, `ParserAgreesOn (spell ts)` is
  equivalent to it.
-/

namespace Silmaril.Wasm.Wax.Full.Fragment.ParseProfile

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Lex

/-- The shared keyword and punctuation spellings (the full lexer's `fixedTokens`; the fragment
lexer's `keywords ++ symbols` has the same elements). -/
def spellings : List String := fixedTokens.map (·.1)

/-- An ASCII identifier text: a letter, or `_` followed by at least one more character, then
letters, digits, `_` or `'`. -/
def identText : List Char → Bool
  | c :: rest => (Identifier.asciiStart c || (c == '_' && !rest.isEmpty)) && rest.all Identifier.asciiCont
  | [] => false

/-- A token of the profile. -/
inductive PTok where
  | word (w : String)
  | ident (x : String)
  deriving DecidableEq, Repr

/-- Its spelling. -/
def PTok.text : PTok → String
  | .word w => w
  | .ident x => x

/-- A fixed spelling, or an ASCII identifier that is not a keyword. -/
def PTok.valid : PTok → Bool
  | .word w => spellings.contains w
  | .ident x => identText x.toList && !spellings.contains x

/-- The fragment lexer's token for a fixed spelling. -/
def fragWord (w : String) : Silmaril.Wasm.Wax.Tok :=
  if Silmaril.Wasm.Wax.keywords.contains w then .kw w else .sym w

/-- The fragment lexer's token. -/
def PTok.frag : PTok → Silmaril.Wasm.Wax.Tok
  | .word w => fragWord w
  | .ident x => .ident x

/-- The full lexer's token. -/
def PTok.full : PTok → Token
  | .word w => (fixedTokens.lookup w).getD .eof
  | .ident x => .ident x

/-- The canonical spelling: each token followed by one space. -/
def spellChars (ts : List PTok) : List Char := ts.flatMap fun t => t.text.toList ++ [' ']

/-- The canonical source of a token list. -/
def spell (ts : List PTok) : String := String.ofList (spellChars ts)

/-- No two consecutive quote tokens. -/
def quoteSafe : List PTok → Bool
  | t :: u :: rest => !(t == .word "'" && u == .word "'") && quoteSafe (u :: rest)
  | _ => true

/-- The profile. -/
def InProfile (ts : List PTok) : Bool := ts.all PTok.valid && quoteSafe ts

/-- The fragment-to-full token translation on the profile's token kinds (other kinds are
outside the profile and map to `eof`). -/
def translate : Silmaril.Wasm.Wax.Tok → Token
  | .kw w | .sym w => (fixedTokens.lookup w).getD .eof
  | .ident x => .ident x
  | _ => .eof

/-- **The grammar obligation:** on a pair of token streams, the full parser accepts whatever
the fragment parser accepts, and the result retracts to the fragment's (normalized) module. -/
def TokenGrammarAgrees (fts : Array Silmaril.Wasm.Wax.Token) (lts : Array LToken) : Prop :=
  ∀ m, Silmaril.Wasm.Wax.parseTokens fts = .ok m →
    ∃ y, parseTokens lts = .ok y ∧ retractModule y = some (normModule m)

end Silmaril.Wasm.Wax.Full.Fragment.ParseProfile
