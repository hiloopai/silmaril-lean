module

/-! # CSS Syntax Level 3: tokens, component values, rules and declarations

The data produced by the tokenizer and parser of CSS Syntax Module Level 3
(W3C Candidate Recommendation Draft, 1 October 2026; pinned in
[docs/projects/css-syntax.md](../../../../docs/projects/css-syntax.md)).
Section numbers below refer to that snapshot.

* `Token` is the token vocabulary of §4. The conceptual `<EOF-token>` is the end
  of a token list and is not a constructor.
* `ComponentValue` is §5.2's component value: a preserved token, a function, or
  a simple block.
* `Declaration`, `Rule`, `BlockItem` and `Stylesheet` are §5.2's parsing results.
  A `{}`-block of a rule holds an ordered mix of rules and lists of declarations
  (§5.5.5); a qualified rule moves the first such list to its declarations and
  turns later ones into nested declarations rules (§5.5.3).

Numbers keep the exact decimal value written in the source: the significand is
the digits of the integer and fraction parts, the value is
`±significand × 10 ^ exponent`. No floating-point rounding is performed, and the
sign character is kept separately so `-0` and `+0` stay distinguishable.

This module fixes syntax only. Property grammars, selectors, the An+B
microsyntax, serialization, the CSSOM and any rendering semantics are outside it.
-/

@[expose] public section

namespace Silmaril.Formats.Css

/-- The sign character of a numeric token (§4). -/
inductive Sign where
  | plus
  | minus
  deriving Repr, DecidableEq, Inhabited

/-- The type flag of `<number-token>` and `<dimension-token>` (§4). -/
inductive NumType where
  | integer
  | number
  deriving Repr, DecidableEq, Inhabited

/-- The exact numeric value of a numeric token: `±significand × 10 ^ exponent`. -/
structure Numeric where
  sign : Option Sign
  significand : Nat
  exponent : Int
  deriving Repr, DecidableEq, Inhabited

/-- The type flag of a `<hash-token>` (§4). -/
inductive HashType where
  | id
  | unrestricted
  deriving Repr, DecidableEq, Inhabited

/-- The tokens of §4. `string`, `url`, `ident`, `function`, `atKeyword` and `hash`
    carry their values after escapes are resolved. -/
inductive Token where
  | ident (value : String)
  | function (name : String)
  | atKeyword (name : String)
  | hash (value : String) (type : HashType)
  | string (value : String)
  | badString
  | url (value : String)
  | badUrl
  | delim (value : Char)
  | number (value : Numeric) (type : NumType)
  | percentage (value : Numeric)
  | dimension (value : Numeric) (type : NumType) (unit : String)
  | unicodeRange (start stop : Nat)
  | whitespace
  | cdo
  | cdc
  | colon
  | semicolon
  | comma
  | openBracket
  | closeBracket
  | openParen
  | closeParen
  | openBrace
  | closeBrace
  deriving Repr, DecidableEq, Inhabited

/-- A half-open interval `[start, stop)` of code point offsets into the
    preprocessed input (§3.3). -/
structure Span where
  start : Nat
  stop : Nat
  deriving Repr, DecidableEq, Inhabited

/-- A token together with the source code points it was produced from. -/
structure Located where
  token : Token
  span : Span
  deriving Repr, DecidableEq, Inhabited

/-- The associated token of a simple block (§5.2). -/
inductive BlockKind where
  | brace
  | bracket
  | paren
  deriving Repr, DecidableEq, Inhabited

/-- The opening token of a simple block. -/
def BlockKind.opening : BlockKind → Token
  | .brace => .openBrace
  | .bracket => .openBracket
  | .paren => .openParen

/-- The mirror variant of the opening token (§5.5.9). -/
def BlockKind.closing : BlockKind → Token
  | .brace => .closeBrace
  | .bracket => .closeBracket
  | .paren => .closeParen

/-- A component value (§5.2). Function and block tokens never appear as
    `preserved`: the parser always turns them into `function` and `block`. -/
inductive ComponentValue where
  | preserved (token : Token)
  | function (name : String) (value : List ComponentValue)
  | block (kind : BlockKind) (value : List ComponentValue)
  deriving Repr, Inhabited, BEq

/-- A declaration (§5.2). `originalText` is the source text of the value, kept
    only for custom properties (§5.5.6). -/
structure Declaration where
  name : String
  value : List ComponentValue
  important : Bool
  originalText : Option String
  deriving Repr, Inhabited, BEq

mutual
/-- A rule (§5.2). A statement at-rule has `block := none`. -/
inductive Rule where
  | atRule (name : String) (prelude : List ComponentValue) (block : Option (List BlockItem))
  | qualified (prelude : List ComponentValue) (declarations : List Declaration)
      (childRules : List Rule)
  /-- A run of declarations that follows a child rule inside a qualified rule. -/
  | nestedDeclarations (declarations : List Declaration)

/-- An item of a `{}`-block's contents (§5.5.5). -/
inductive BlockItem where
  | rule (rule : Rule)
  | declarations (declarations : List Declaration)
end

deriving instance Repr, BEq for Rule, BlockItem

instance : Inhabited Rule := ⟨.nestedDeclarations []⟩

/-- A stylesheet: its list of rules (§5.2). -/
structure Stylesheet where
  rules : List Rule
  deriving Repr, Inhabited, BEq

/-! ## Context validity

§5.5 lets each rule and declaration be dropped when it is not "valid in the
current context". CSS Syntax leaves that judgment to the specifications that
define rules and properties. `Validity` makes it a parameter; `Validity.generic`
accepts everything, which is the reading of a generic syntax processor. -/

/-- The innermost construct whose block is being parsed. -/
inductive Context where
  | stylesheet
  | atRule (name : String)
  | qualifiedRule
  deriving Repr, DecidableEq, Inhabited

/-- Context-validity judgments consulted by the parser (§5.5.2, §5.5.3, §5.5.6). -/
structure Validity where
  atRule : Context → Rule → Bool
  qualifiedRule : Context → Rule → Bool
  declaration : Context → Declaration → Bool

/-- Every rule and declaration is valid. -/
def Validity.generic : Validity := ⟨fun _ _ => true, fun _ _ => true, fun _ _ => true⟩

/-! ## Diagnostics

Each `This is a parse error` step of §4.3 and §5.5 in the pinned snapshot is
recorded with the code point offset where it occurs. In addition, EOF inside a
simple block or function is reported (`eofInSimpleBlock`, `eofInFunction`), as
in the 2021 Candidate Recommendation Draft; the 2026 snapshot dropped those
two parse errors. Parse errors never stop parsing: the result is the
one the recovery rules produce. -/

inductive DiagnosticKind where
  /-- §4.3.2: a comment ran to the end of the input. -/
  | eofInComment
  /-- §4.3.5: a string ran to the end of the input. -/
  | eofInString
  /-- §4.3.5: an unescaped newline ended a string; a `<bad-string-token>` follows. -/
  | newlineInString
  /-- §4.3.6: an unquoted URL ran to the end of the input. -/
  | eofInUrl
  /-- §4.3.6: a quote, `(`, non-printable code point or invalid escape in an unquoted URL. -/
  | badUrl
  /-- §4.3.7: a `\` was the last code point of the input. -/
  | eofInEscape
  /-- §4.3.1: a `\` followed by a newline outside a string. -/
  | invalidEscape
  /-- §5.5.3: the input ended inside a qualified rule's prelude. -/
  | eofInQualifiedRule
  /-- §5.5.3: the stop token appeared inside a qualified rule's prelude. -/
  | stopInQualifiedRule
  /-- §5.5.3: a `}` appeared inside a top-level qualified rule's prelude. -/
  | closeBraceInQualifiedRule
  /-- §5.5.7: a `}` appeared in a non-nested list of component values. -/
  | closeBraceInValue
  /-- §5.5.9 (a parse error in the 2021 draft, not in the pinned 2026 text): the
      input ended inside a simple block. The offset is the opening token's. -/
  | eofInSimpleBlock
  /-- §5.5.10 (a parse error in the 2021 draft, not in the pinned 2026 text): the
      input ended inside a function. The offset is the function token's. -/
  | eofInFunction
  /-- Not in the specification: the fuel bound of an executable loop ran out.
      The bounds are chosen so this does not happen; tests check its absence. -/
  | fuelExhausted
  deriving Repr, DecidableEq, Inhabited

structure Diagnostic where
  kind : DiagnosticKind
  offset : Nat
  deriving Repr, DecidableEq, Inhabited

end Silmaril.Formats.Css
