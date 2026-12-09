module

public import Silmaril.Formats.JsonDemo.KLexer.Defs
public import Silmaril.Formats.JsonDemo.KParser.Defs
public import Silmaril.Formats.Footprint.Defs
public import Silmaril.Formats.FileSpan.Defs
public import Silmaril.Formats.RelativeCST.Defs

/-! # Concrete JSON footprint observation over KBytes token sequences

This module builds a concrete syntax observation on top of the existing
`Silmaril.Formats.JsonDemo.KLexer` and `.KParser` endpoints.  It assigns
`Footprint` values to tokens and to token lists corresponding to parsed JSON
expressions, using exact byte spans from `KToken.span` and the file-tag layer
of `FileSpan`.

## Scope and honesty policy

`klex` drops whitespace: each `KToken.span` covers exactly the significant bytes
of one lexeme.  Bytes between consecutive token spans are *trivia* (JSON
whitespace only, guaranteed by the lexer).  These are **known uncovered regions**
— not unknown source: the lexer accounted for them deliberately.

The module is explicit about this:

* A single-token footprint is `Complete`: the token's bytes are fully known.
* The merged footprint of a token list is `Complete`: each token's bytes are
  fully known.  The safe hull of this footprint spans trivia bytes that are
  not in any token, but those bytes are *known* to be absent from the
  significant-token coverage — they are not unobserved.
* Use `triviaGaps` to enumerate the known uncovered regions explicitly.
* `Footprint.incomplete` is reserved for a **genuinely larger observation
  target** whose tokens are only partially available — e.g., an inner window
  that lacks the outer delimiter tokens of a compound value.

## AST provenance policy

A `KLexed` value `kl` paired with `kParseTokens kl = Except.ok v` proves that
*all* tokens in `kl` were consumed to produce `v`.  The `Complete` footprint of
`kl.toList` is therefore the full source coverage for `v`.

For a **strict inner token window** (tokens of a sub-expression without the
outer delimiter tokens of the containing compound value), the footprint is
**Incomplete**: the outer delimiter tokens are genuinely unobserved at this
provenance level.

Scalar values (`number`, `bool`, `null`, `string`) have a single token and get
`Complete` provenance directly — no delimiter logic is needed.

## erase / reconstruct round-trip

`tokenErasedRCST` builds an `RCST Unit Unit` leaf (a `ref`) by erasing a
token's absolute span relative to a root span.  `RCST.reconstruct source root ref`
recovers the original byte slice.  `Thms` provides round-trip witnesses.
-/

@[expose] public section

namespace Silmaril.Formats.JsonDemo.KFootprint

open Silmaril
open Silmaril.Formats.FileSpan (FileSpan)
open Silmaril.Formats.Footprint (Footprint Coverage)
open Silmaril.Formats.RelativeCST (RCST CSLeaf ASTObs)

universe u

variable {FileId : Type u} [DecidableEq FileId]

-- ---------------------------------------------------------------------------
-- Token → FileSpan and single-token footprint
-- ---------------------------------------------------------------------------

/-- Wrap a token's span as a file-tagged span. -/
def tokenFileSpan (file : FileId) (tok : KToken) : FileSpan FileId :=
  ⟨file, tok.span⟩

/-- The footprint of a single KToken: a `Complete` singleton covering exactly
the token's `[span.start, span.stop)` bytes.  Trivia outside this range is a
known uncovered region, not an unobserved one. -/
def tokenFootprint (file : FileId) (tok : KToken) : Footprint FileId :=
  Footprint.singleton (tokenFileSpan file tok)

-- ---------------------------------------------------------------------------
-- Trivia gap detection: known uncovered regions
-- ---------------------------------------------------------------------------

/-- The half-open gap `[a.span.stop, b.span.start)` between two consecutive
significant tokens.  Returns `none` when the tokens are immediately adjacent
(`a.span.stop = b.span.start`; no whitespace bytes between them).

The gap bytes are **known uncovered**: they are JSON whitespace that `klex`
intentionally dropped.  They are not unknown source — the lexer accounted
for them. -/
def triviaGap (a b : KToken) : Option Span :=
  if a.span.stop < b.span.start
  then some ⟨a.span.stop, b.span.start - a.span.stop⟩
  else none

/-- All known uncovered regions between consecutive tokens in the list.
Each entry is a whitespace byte range not covered by any token. -/
def triviaGaps (toks : List KToken) : List Span :=
  (toks.zip toks.tail).filterMap (fun (a, b) => triviaGap a b)

-- ---------------------------------------------------------------------------
-- Token-list footprints (Complete; trivia gaps are known uncovered)
-- ---------------------------------------------------------------------------

/-- Merge the footprints of a list of tokens.  The result is `Complete`:
each individual token's bytes are fully known.  The safe hull may span
trivia bytes not in any token, but those are known uncovered regions — not
unobserved.  Use `triviaGaps` to enumerate them explicitly. -/
def tokenListFootprint (file : FileId) (toks : List KToken) : Footprint FileId :=
  toks.foldl (fun fp tok => fp.merge (tokenFootprint file tok)) Footprint.empty

/-- The `Complete` footprint for a successfully-lexed buffer.  This is the
right footprint to assign to a `Value v` obtained from
`kParseTokens kl = Except.ok v`: all tokens in `kl` were consumed to produce
`v`, so this footprint covers all significant bytes of `v`. -/
def kLexedFootprint (file : FileId) (kl : KLexed) : Footprint FileId :=
  tokenListFootprint file kl.toList

-- ---------------------------------------------------------------------------
-- Incomplete footprint: inner token windows lacking outer delimiters
-- ---------------------------------------------------------------------------

/-- The footprint for a strict inner token window — a sub-sequence of tokens
that produced a sub-expression but lacks the outer delimiter tokens of the
enclosing compound value.

This is `Incomplete` because the outer delimiter tokens are not in the window;
we cannot claim `Complete` coverage for the compound value as a whole.

Contrast with `kLexedFootprint`: when the full `KLexed` is available and
`kParseTokens kl = Except.ok v`, use `kLexedFootprint` for `Complete`
provenance at the root.

Scalars (`number`, `bool`, `null`, `string`) have a single token with
`Complete` provenance; use `KToken.footprint` directly. -/
def innerTokensFootprint (file : FileId) (innerToks : List KToken) : Footprint FileId :=
  let fp := tokenListFootprint file innerToks
  { fp with coverage := .incomplete }

-- ---------------------------------------------------------------------------
-- Token leaf RCST: erase and reconstruct a single token's bytes
-- ---------------------------------------------------------------------------

/-- Build the erased leaf (a `ref`) for `tok` relative to `root`.  Returns
`none` when `tok.span` does not lie within `root`. -/
def tokenErasedRCST (root : Span) (tok : KToken) :
    Option (RCST Unit Unit) := do
  let rel ← Span.erase root tok.span
  return .leaf (.ref rel)

/-- Build an `RCST Unit KBytes` leaf for `tok` by slicing `source`.  Returns
`none` when the token's span does not fit `source`. -/
def tokenSuppliedRCST (source : KBytes) (tok : KToken) :
    Option (RCST Unit KBytes) := do
  let bytes ← source.sliceSpan? tok.span
  return .leaf (.supplied tok.span bytes)

-- ---------------------------------------------------------------------------
-- Pipeline observation wrapper and ASTObs over parsed values
-- ---------------------------------------------------------------------------

/-- A pipeline observation: wraps a parsed `Value` with its file-tagged root
span and loss-aware footprint.  The root span is `some s` when the full
`KLexed` footprint hull is available; `none` when tracking only a strict inner
window. -/
structure ParsedObservation where
  value     : Value
  root      : Option (FileSpan Unit)
  footprint : Footprint Unit

/-- Run `klex` then `kParseTokens` on `source`.  On success, records the
parsed value, the `kLexedFootprint` hull as the root span, and the full
`Complete` footprint for the token list.  Returns `none` on any lex/parse
error. -/
def parseWithObs (source : KBytes) : Option ParsedObservation :=
  match klex source with
  | .error _ => none
  | .ok kl =>
    match kParseTokens kl with
    | .error _ => none
    | .ok v => some
        { value    := v
        , root     := (kLexedFootprint () kl).safeHull
        , footprint := kLexedFootprint () kl }

/-- `ASTObs` over `ParsedObservation` reading from the wrapper's recorded
root/footprint.  `childCount = none` documents the honesty policy: locating
the root does **not** imply that descendants are located independently. -/
def parsedASTObs : ASTObs ParsedObservation Unit :=
  { nodeSpan   := fun obs => obs.root.map (·.span)
  , childCount := fun _   => none
  , isLeaf     := fun _   => false
  , footprint  := fun obs => obs.footprint }

end Silmaril.Formats.JsonDemo.KFootprint

end
