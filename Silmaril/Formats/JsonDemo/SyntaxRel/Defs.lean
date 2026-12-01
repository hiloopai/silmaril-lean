module

public import Silmaril.Formats.JsonDemo.Defs
public import Silmaril.Formats.SyntaxRel.Defs

/-!
# A checked JsonDemo instance of the generic syntax relations

This module instantiates the reusable `Silmaril.Formats.SyntaxRel` vocabulary on
the existing RFC 8259 JSON demo (`Silmaril.Formats.JsonDemo`), reusing its
scanner, parser and `Value` AST *verbatim*: nothing here re-implements or edits
the scan/parse/storage cores.

The three primitive relations of `SyntaxRel` are supplied as:

* `abs` — abstraction by the real parser: a scanned concrete tree abstracts to
  `a` exactly when parsing its *significant* tokens returns `.ok a`. This reuses
  `Scanned.significant` (trivia dropped) and `parseTokens`.
* `yield` — the graph of `Scanned.pieces`: a concrete tree yields *exactly* its
  own ordered, trivia-retaining piece list.
* `family` — a sound per-piece byte family: a whitespace piece is spelled by its
  single byte (and only when that byte really is JSON whitespace); a significant
  piece is spelled by any byte string the *verified scanner* reads as exactly
  one token of that kind (`IsolatedSpelling`). Soundness is `family_sound`
  (in `Thms`); because each significant spelling is pinned to an isolated scan,
  this never silently assumes that concatenating two lexemes re-lexes validly.

The witness bytes exercised in `Thms` are two genuine JSON spellings of `null`:
`"null"` and `" null"` (a leading space). They scan to the two concrete trees
`nullScan` / `nullWsScan` and both abstract to `Value.null`.
-/

@[expose] public section

namespace Silmaril.Formats.JsonDemo.SyntaxRel

open Silmaril.Formats.Tokenization (Bytes Family)
open Silmaril.Formats.SyntaxRel

/-! ## The three primitive relations, instantiated on the JSON demo -/

/-- Abstraction by the real parser: `c` abstracts to `a` when parsing the
significant tokens of `c` returns `.ok a`. Reuses `Scanned.significant` and
`parseTokens` unchanged. -/
def abs : Abstract Scanned Value :=
  fun c a => parseTokens c.significant = .ok a

/-- Yield is the graph of `Scanned.pieces`: a concrete tree yields exactly its
own ordered, trivia-retaining piece list. -/
def yield : Yield Scanned Piece :=
  fun c ts => ts = c.pieces

/-- `b` is an isolated spelling of `kind`: the verified scanner reads `b` as
exactly one significant token of that kind (at offset `0`, consuming all of `b`). -/
def IsolatedSpelling (kind : TokenKind) (b : Bytes) : Prop :=
  scan b = .ok ⟨[.significant ⟨kind, 0⟩], b.length⟩

/-- The sound per-piece byte family. Whitespace spells its single byte (only when
that byte is genuine JSON whitespace); a significant piece spells any byte string
the scanner isolates as exactly that token kind. -/
def family : Family Piece :=
  fun p b => match p with
    | .whitespace byte _ => b = [byte] ∧ Internal.whitespace byte.toNat = true
    | .significant tok => IsolatedSpelling tok.kind b

/-! ## Derived relations for this instance -/

/-- Bytes spelled by a concrete tree in this instance. -/
abbrev Spell : Scanned → Bytes → Prop := Silmaril.Formats.SyntaxRel.Spell yield family

/-- Bytes rendering an abstract value in this instance (AST → CST → bytes). -/
abbrev Render : Value → Bytes → Prop := Silmaril.Formats.SyntaxRel.Render abs yield family

/-- Bytes recognized as an abstract value in this instance (the parse direction). -/
abbrev Recognize : Bytes → Value → Prop := Silmaril.Formats.SyntaxRel.Recognize abs yield family

/-! ## The two concrete witnesses -/

/-- The bytes of `"null"`. -/
def nullBytes : Bytes := [0x6E, 0x75, 0x6C, 0x6C]

/-- The bytes of `" null"` (a leading space, then `null`). -/
def nullWsBytes : Bytes := [0x20, 0x6E, 0x75, 0x6C, 0x6C]

/-- The concrete tree the scanner produces for `"null"`. -/
def nullScan : Scanned := ⟨[.significant ⟨.null, 0⟩], 4⟩

/-- The concrete tree the scanner produces for `" null"` (trivia retained). -/
def nullWsScan : Scanned := ⟨[.whitespace 0x20 0, .significant ⟨.null, 1⟩], 5⟩

/-- A printer that emits the canonical `"null"` spelling for the demonstrated
fragment. Only the `null` value is pinned down; other values are out of scope. -/
def canonicalNullPrinter : Value → Bytes
  | .null => nullBytes
  | _ => []

end Silmaril.Formats.JsonDemo.SyntaxRel

end
