module

public import Silmaril.Formats.JsonDemo.KFootprint.Defs
meta import Silmaril.Formats.JsonDemo.KFootprint.Defs
meta import Silmaril.Formats.JsonDemo.KLexer.Defs
meta import Silmaril.Formats.JsonDemo.KParser.Defs

/-! # Concrete witness values for the KFootprint theorems

This module defines the concrete byte buffers, pre-computed `KLexed` values,
and individual token witnesses used by `Silmaril.Formats.JsonDemo.KFootprint.Thms`.

Three inputs are exercised:

1. **`{"x":[1,2]}`** — 11 bytes, no trivia.
2. **`[ 1 , 2 ]`** — 9 bytes, 4 trivia gaps.
3. **`[]`** — 2 bytes, boundary / missing-element case.

## Consistency policy

The `KLexed` values are defined directly (not by running `klex`) so that all
structural theorems in `Thms` hold by definitional reduction.  Consistency with
the actual lexer and parser is stated as `#guard` checks (compiled evaluation).

## End-to-end guards

The guards in §4 drive `kLexedFootprint`, `triviaGaps`, and `tokenErasedRCST`
directly from `klex` output — not from pre-constructed witnesses.  This
confirms the functions behave consistently with what the lexer produces.

Do not import this module from outside `Silmaril.Formats.JsonDemo.KFootprint`.
-/

@[expose] public section

namespace Silmaril.Proofs.Formats.JsonDemo.KFootprint.Witnesses

open Silmaril
open Silmaril.Formats.JsonDemo
open Silmaril.Formats.JsonDemo.KFootprint
open Silmaril.Formats.Footprint (Footprint Coverage)
open Silmaril.Formats.FileSpan (FileSpan)

-- ===========================================================================
-- §1  Compact nested object: `{"x":[1,2]}`
-- ===========================================================================

/-!
Input bytes (11, no whitespace):

| index | byte | token (kind, span)              |
|-------|------|---------------------------------|
|  0    | 0x7B | objectOpen   span [0, 1)        |
|  1–3  |      | string "x"   span [1, 4)        |
|  4    | 0x3A | colon        span [4, 5)        |
|  5    | 0x5B | arrayOpen    span [5, 6)        |
|  6    | 0x31 | number "1"   span [6, 7)        |
|  7    | 0x2C | comma        span [7, 8)        |
|  8    | 0x32 | number "2"   span [8, 9)        |
|  9    | 0x5D | arrayClose   span [9, 10)       |
| 10    | 0x7D | objectClose  span [10, 11)      |

No trivia bytes: every byte in [0, 11) is covered by exactly one token.
-/

def nestedBytes : KBytes :=
  KBytes.leaf 11 (KBytes.leVal
    [0x7B, 0x22, 0x78, 0x22, 0x3A, 0x5B, 0x31, 0x2C, 0x32, 0x5D, 0x7D])

def nestedObjectOpenToken  : KToken := ⟨.objectOpen,  ⟨0,  1⟩⟩
def nestedKeyToken         : KToken := ⟨.string "x",  ⟨1,  3⟩⟩
def nestedColonToken       : KToken := ⟨.colon,        ⟨4,  1⟩⟩
def nestedArrayOpenToken   : KToken := ⟨.arrayOpen,    ⟨5,  1⟩⟩
def nestedNumber1Token     : KToken := ⟨.number "1",   ⟨6,  1⟩⟩
def nestedCommaToken       : KToken := ⟨.comma,        ⟨7,  1⟩⟩
def nestedNumber2Token     : KToken := ⟨.number "2",   ⟨8,  1⟩⟩
def nestedArrayCloseToken  : KToken := ⟨.arrayClose,   ⟨9,  1⟩⟩
def nestedObjectCloseToken : KToken := ⟨.objectClose,  ⟨10, 1⟩⟩

def nestedKTokenList : List KToken :=
  [ nestedObjectOpenToken, nestedKeyToken,    nestedColonToken, nestedArrayOpenToken
  , nestedNumber1Token,    nestedCommaToken,  nestedNumber2Token
  , nestedArrayCloseToken, nestedObjectCloseToken ]

def nestedKlexed : KLexed :=
  { tokens := KTokens.ofList nestedKTokenList, endOffset := 11 }

def nestedValue : Value :=
  .object [("x", .array [.number "1", .number "2"])]

-- ===========================================================================
-- §2  Spaced array: `[ 1 , 2 ]`
-- ===========================================================================

/-!
Input bytes (9, with 4 trivia bytes):

| index | byte | token / trivia                  |
|-------|------|---------------------------------|
|  0    | 0x5B | arrayOpen    span [0, 1)        |
|  1    | 0x20 | **trivia**   gap  [1, 2)        |
|  2    | 0x31 | number "1"   span [2, 3)        |
|  3    | 0x20 | **trivia**   gap  [3, 4)        |
|  4    | 0x2C | comma        span [4, 5)        |
|  5    | 0x20 | **trivia**   gap  [5, 6)        |
|  6    | 0x32 | number "2"   span [6, 7)        |
|  7    | 0x20 | **trivia**   gap  [7, 8)        |
|  8    | 0x5D | arrayClose   span [8, 9)        |

5 significant tokens; trivia bytes at positions 1, 3, 5, 7 are **not** covered
by any token footprint — they are known uncovered regions.
-/

def spacedBytes : KBytes :=
  KBytes.leaf 9 (KBytes.leVal
    [0x5B, 0x20, 0x31, 0x20, 0x2C, 0x20, 0x32, 0x20, 0x5D])

def spacedArrayOpenToken   : KToken := ⟨.arrayOpen,  ⟨0, 1⟩⟩
def spacedNumber1Token     : KToken := ⟨.number "1", ⟨2, 1⟩⟩
def spacedCommaToken       : KToken := ⟨.comma,       ⟨4, 1⟩⟩
def spacedNumber2Token     : KToken := ⟨.number "2", ⟨6, 1⟩⟩
def spacedArrayCloseToken  : KToken := ⟨.arrayClose, ⟨8, 1⟩⟩

def spacedKTokenList : List KToken :=
  [ spacedArrayOpenToken, spacedNumber1Token, spacedCommaToken
  , spacedNumber2Token,   spacedArrayCloseToken ]

def spacedKlexed : KLexed :=
  { tokens := KTokens.ofList spacedKTokenList, endOffset := 9 }

def spacedValue : Value := .array [.number "1", .number "2"]

-- ===========================================================================
-- §3  Empty array: `[]`
-- ===========================================================================

def emptyArrayBytes : KBytes :=
  KBytes.leaf 2 (KBytes.leVal [0x5B, 0x5D])

def emptyArrayOpenToken  : KToken := ⟨.arrayOpen,  ⟨0, 1⟩⟩
def emptyArrayCloseToken : KToken := ⟨.arrayClose, ⟨1, 1⟩⟩

def emptyArrayKTokenList : List KToken :=
  [ emptyArrayOpenToken, emptyArrayCloseToken ]

def emptyArrayKlexed : KLexed :=
  { tokens := KTokens.ofList emptyArrayKTokenList, endOffset := 2 }

end Silmaril.Proofs.Formats.JsonDemo.KFootprint.Witnesses

end

-- ===========================================================================
-- §4  Consistency and end-to-end guards
-- These run via compiled evaluation (meta context).
-- ===========================================================================

open Silmaril
open Silmaril.Formats.JsonDemo
open Silmaril.Formats.JsonDemo.KFootprint
open Silmaril.Formats.Footprint (Coverage)
open Silmaril.Formats.FileSpan (FileSpan)
open Silmaril.Formats.RelativeCST (RCST CSLeaf)
open Silmaril.Proofs.Formats.JsonDemo.KFootprint.Witnesses

-- Lexer consistency: hand-constructed token lists match what klex produces
#guard (klex nestedBytes).toOption.map (·.tokens.toList) == some nestedKTokenList
#guard (klex nestedBytes).toOption.map (·.endOffset) == some 11
#guard (klex spacedBytes).toOption.map (·.tokens.toList) == some spacedKTokenList
#guard (klex spacedBytes).toOption.map (·.endOffset) == some 9
#guard (klex emptyArrayBytes).toOption.map (·.tokens.toList) == some emptyArrayKTokenList

-- Parser consistency: kParseTokens agrees with the expected values
#guard (kParseTokens nestedKlexed).toOption == some nestedValue
#guard (kParseTokens spacedKlexed).toOption == some spacedValue
#guard (kParseTokens emptyArrayKlexed).toOption == some (.array [])

-- End-to-end §A: kLexedFootprint driven from actual klex output is Complete
-- for compact JSON (no trivia gaps).
#guard (klex nestedBytes).toOption.map (fun kl => kLexedFootprint () kl |>.coverage) == some Coverage.complete
#guard (klex nestedBytes).toOption.map (fun kl => kLexedFootprint () kl |>.safeHull) == some (some (⟨(), ⟨0, 11⟩⟩ : FileSpan Unit))
#guard (klex nestedBytes).toOption.map (fun kl => triviaGaps kl.toList) == some []

-- End-to-end §B: kLexedFootprint from klex spacedBytes is Complete; trivia
-- gaps are the known uncovered regions at positions 1, 3, 5, 7.
#guard (klex spacedBytes).toOption.map (fun kl => kLexedFootprint () kl |>.coverage) == some Coverage.complete
#guard (klex spacedBytes).toOption.map (fun kl => kLexedFootprint () kl |>.safeHull) == some (some (⟨(), ⟨0, 9⟩⟩ : FileSpan Unit))
#guard (klex spacedBytes).toOption.map (fun kl => triviaGaps kl.toList) == some [(⟨1, 1⟩ : Span), ⟨3, 1⟩, ⟨5, 1⟩, ⟨7, 1⟩]

-- End-to-end §C: RCST erase from actual klex output.
-- The first token of `[]` (arrayOpen at [0,1)) erases to ref ⟨0,1⟩ relative
-- to root [0,2).
-- Use a helper to extract the Span from an erased RCST leaf without
-- needing BEq on RCST.
open Silmaril.Formats.RelativeCST (RCST CSLeaf) in
private def rcstRefSpan? : Option (RCST Unit Unit) → Option Span
  | some (.leaf (.ref rel)) => some rel
  | _ => none

#guard rcstRefSpan? ((klex emptyArrayBytes).toOption.bind (·.toList.head?) |>.bind (tokenErasedRCST ⟨0, 2⟩)) == some (⟨0, 1⟩ : Span)

-- ===========================================================================
-- §5  Pipeline guards: parseWithObs running klex → kParseTokens → ASTObs
-- ===========================================================================

-- Full pipeline for {"x":[1,2]}: correct parsed value returned.
#guard (parseWithObs nestedBytes).map (·.value) == some nestedValue

-- Full pipeline: ASTObs nodeSpan returns the 11-byte root hull.
#guard (parseWithObs nestedBytes).map (fun obs => parsedASTObs.nodeSpan obs) ==
    some (some (⟨0, 11⟩ : Span))

-- Full pipeline: ASTObs footprint is Complete.
#guard (parseWithObs nestedBytes).map (fun obs => (parsedASTObs.footprint obs).coverage) ==
    some Coverage.complete

-- Full pipeline: ASTObs safeHull succeeds and returns the 11-byte file-tagged span.
#guard (parseWithObs nestedBytes).map (fun obs => (parsedASTObs.footprint obs).safeHull) ==
    some (some (⟨(), ⟨0, 11⟩⟩ : FileSpan Unit))

-- Untracked child: an observation without the outer delimiter span.
-- Located root does NOT imply located descendants.
private def innerArrObs : ParsedObservation :=
  { value    := spacedValue
  , root     := none
  , footprint := innerTokensFootprint ()
        [spacedNumber1Token, spacedCommaToken, spacedNumber2Token] }

-- nodeSpan is none: outer span not tracked at this level.
#guard parsedASTObs.nodeSpan innerArrObs == (none : Option Span)

-- safeHull is none: Incomplete footprint blocks hull computation.
#guard (parsedASTObs.footprint innerArrObs).safeHull == (none : Option (FileSpan Unit))

-- ===========================================================================
-- §6  RCST pipeline guard: build erased tree from actual klex tokens → reconstruct
-- ===========================================================================

-- Extract the absolute spans of supplied leaves from a reconstructed RCST tree.
private def rcstReconSpans : RCST Unit KBytes → List Span
  | .node _ _ cs => cs.filterMap fun c => match c with
      | .leaf (.supplied abs _) => some abs
      | _ => none
  | .leaf (.supplied abs _) => [abs]
  | _ => []

-- Build an erased RCST node tree from actual klex output (not hand-constructed
-- positions), then reconstruct and verify the leaf spans.
-- For `[]`: two leaf spans [0,1) and [1,2) are recovered from the source.
#guard (klex emptyArrayBytes).toOption.bind (fun kl =>
    let root : Span := ⟨0, kl.endOffset⟩
    let erased : RCST Unit Unit :=
      .node () root (kl.toList.filterMap (tokenErasedRCST root))
    (RCST.reconstruct emptyArrayBytes root erased).map rcstReconSpans) ==
  some [⟨0, 1⟩, ⟨1, 1⟩]
