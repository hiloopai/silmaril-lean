module

public import Silmaril.Formats.JsonDemo.KFootprint.Defs
public import Silmaril.Formats.Footprint.Thms
public import Silmaril.Proofs.Formats.JsonDemo.KFootprint.Witnesses

/-! # Structural theorems for the KFootprint demo

This module provides definitionally-verified examples of the footprint
observations from `Silmaril.Formats.JsonDemo.KFootprint.Defs`, exercised on
three concrete JSON inputs:

1. **`{"x":[1,2]}`** — 11 bytes, no trivia.  Exact token spans for all 9 tokens,
   Complete footprints and their safe hulls, and RCST erase / reconstruct
   round-trips for two specific tokens.

2. **`[ 1 , 2 ]`** — 9 bytes, 4 trivia gaps.  Demonstrates that
   `triviaGaps` returns the four known uncovered regions, while
   `tokenListFootprint` on the same list stays **Complete** (the gaps are
   *known* uncovered, not unknown).  The inner-token sub-window
   (`innerTokensFootprint`) is **Incomplete**: the array delimiters are not
   present, so coverage cannot be claimed for the full array.

3. **`[]`** — 2 bytes.  Empty array: 2 adjacent tokens, no trivia, hull [0,2);
   RCST erase / reconstruct for each token.

## Coverage semantics

A gap in a significant-token footprint is a *known uncovered region*: `klex`
intentionally dropped those whitespace bytes.  `tokenListFootprint` stays
**Complete** even when gaps exist; use `triviaGaps` to enumerate them.

**Incomplete** means a genuinely larger observation target: the outer delimiter
tokens of a compound value are absent from the window, so the full value's
coverage cannot be asserted.  Scalar values (`number`, `bool`, `null`,
`string`) are **Complete** from their single token.

## AST provenance policy

A `KLexed` value paired with `kParseTokens kl = Except.ok v` proves all tokens
were consumed to produce `v`.  The Complete footprint of `kl.toList` covers all
significant bytes of `v`.  For a strict inner window (tokens without outer
delimiters), use `innerTokensFootprint` to signal Incomplete provenance.

The parse consistency (`kParseTokens nestedKlexed = Except.ok nestedValue`) is
verified by `#guard` in `Witnesses` (compiled evaluation).

## Proof style

Structural facts (token spans, trivia gaps, footprint hulls, RCST erase /
reconstruct) are verified by `rfl`.  Safety properties use `safeHull_incomplete`
together with `rfl` on the coverage tag.
-/

@[expose] public section

namespace Silmaril.Formats.JsonDemo.KFootprint

open Silmaril
open Silmaril.Formats.FileSpan (FileSpan)
open Silmaril.Formats.Footprint (Footprint Coverage safeHull_incomplete)
open Silmaril.Formats.RelativeCST (RCST CSLeaf ASTObs)
open Silmaril.Proofs.Formats.JsonDemo.KFootprint.Witnesses

-- Use `Unit` as the file identifier throughout (single in-memory buffer).

-- ===========================================================================
-- §1  Compact nested object: `{"x":[1,2]}` — exact token spans
-- ===========================================================================

/-- objectOpen spans bytes [0,1). -/
theorem nested_objectOpen_span : nestedObjectOpenToken.span = ⟨0, 1⟩ := rfl

/-- string "x" spans bytes [1,4): two quote bytes and `x`. -/
theorem nested_key_span : nestedKeyToken.span = ⟨1, 3⟩ := rfl

/-- colon spans bytes [4,5). -/
theorem nested_colon_span : nestedColonToken.span = ⟨4, 1⟩ := rfl

/-- arrayOpen spans bytes [5,6). -/
theorem nested_arrayOpen_span : nestedArrayOpenToken.span = ⟨5, 1⟩ := rfl

/-- number "1" spans bytes [6,7). -/
theorem nested_number1_span : nestedNumber1Token.span = ⟨6, 1⟩ := rfl

/-- comma spans bytes [7,8). -/
theorem nested_comma_span : nestedCommaToken.span = ⟨7, 1⟩ := rfl

/-- number "2" spans bytes [8,9). -/
theorem nested_number2_span : nestedNumber2Token.span = ⟨8, 1⟩ := rfl

/-- arrayClose spans bytes [9,10). -/
theorem nested_arrayClose_span : nestedArrayCloseToken.span = ⟨9, 1⟩ := rfl

/-- objectClose spans bytes [10,11). -/
theorem nested_objectClose_span : nestedObjectCloseToken.span = ⟨10, 1⟩ := rfl

/-- endOffset = 11. -/
theorem nested_endOffset : nestedKlexed.endOffset = 11 := rfl

-- ===========================================================================
-- §2  No trivia gaps in compact JSON
-- ===========================================================================

/-- objectOpen ends at 1; string "x" begins at 1 — adjacent, no gap. -/
theorem nested_no_gap_objectOpen_key :
    triviaGap nestedObjectOpenToken nestedKeyToken = none := rfl

/-- string "x" ends at 4; colon begins at 4. -/
theorem nested_no_gap_key_colon :
    triviaGap nestedKeyToken nestedColonToken = none := rfl

/-- colon ends at 5; arrayOpen begins at 5. -/
theorem nested_no_gap_colon_arrayOpen :
    triviaGap nestedColonToken nestedArrayOpenToken = none := rfl

/-- arrayOpen ends at 6; number "1" begins at 6. -/
theorem nested_no_gap_arrayOpen_1 :
    triviaGap nestedArrayOpenToken nestedNumber1Token = none := rfl

/-- number "1" ends at 7; comma begins at 7. -/
theorem nested_no_gap_1_comma :
    triviaGap nestedNumber1Token nestedCommaToken = none := rfl

/-- comma ends at 8; number "2" begins at 8. -/
theorem nested_no_gap_comma_2 :
    triviaGap nestedCommaToken nestedNumber2Token = none := rfl

/-- number "2" ends at 9; arrayClose begins at 9. -/
theorem nested_no_gap_2_arrayClose :
    triviaGap nestedNumber2Token nestedArrayCloseToken = none := rfl

/-- arrayClose ends at 10; objectClose begins at 10. -/
theorem nested_no_gap_arrayClose_objectClose :
    triviaGap nestedArrayCloseToken nestedObjectCloseToken = none := rfl

/-- No trivia gaps exist between any consecutive tokens in compact JSON. -/
theorem nested_no_trivia_gaps : triviaGaps nestedKTokenList = [] := rfl

-- ===========================================================================
-- §3  Single-token footprints — Complete singletons
-- ===========================================================================

/-- The objectOpen token footprint is a Complete singleton over [0,1). -/
theorem nested_objectOpen_footprint_hull :
    (tokenFootprint () nestedObjectOpenToken).safeHull = some ⟨(), ⟨0, 1⟩⟩ := rfl

/-- The arrayOpen token footprint is a Complete singleton over [5,6). -/
theorem nested_arrayOpen_footprint_hull :
    (tokenFootprint () nestedArrayOpenToken).safeHull = some ⟨(), ⟨5, 1⟩⟩ := rfl

/-- The string key "x" footprint covers [1,4): 3 bytes. -/
theorem nested_key_footprint_hull :
    (tokenFootprint () nestedKeyToken).safeHull = some ⟨(), ⟨1, 3⟩⟩ := rfl

-- ===========================================================================
-- §4  Scalar provenance: Complete from a single token
-- ===========================================================================

/-! Scalar values (`number`, `bool`, `null`, `string`) carry a single token and
get **Complete** provenance directly.  No delimiter logic is needed.
Compare with §7 below, which demonstrates Incomplete for a strict inner window
that lacks outer delimiter tokens. -/

/-- `number "1"` has a Complete single-token footprint covering [6,7). -/
theorem nested_number1_complete :
    (tokenFootprint () nestedNumber1Token).coverage = .complete := rfl

/-- The hull of the number "1" footprint is [6,7). -/
theorem nested_number1_hull :
    (tokenFootprint () nestedNumber1Token).safeHull = some ⟨(), ⟨6, 1⟩⟩ := rfl

-- ===========================================================================
-- §5  Full-document footprint (all 9 tokens, no trivia)
-- ===========================================================================

/-- The merged footprint of all 9 tokens is Complete (each token contributes a
Complete singleton; merging Complete footprints gives Complete). -/
theorem nested_full_footprint_complete :
    (tokenListFootprint () nestedKTokenList).coverage = .complete := rfl

/-- The hull of the full token footprint spans [0,11) — the full buffer.
The safe hull is returned because the footprint is Complete.
*Note*: this hull is a bound on significant-byte extents; there are no trivia
bytes in compact JSON, so here it also equals the byte-exact extent. -/
theorem nested_full_footprint_hull :
    (tokenListFootprint () nestedKTokenList).safeHull = some ⟨(), ⟨0, 11⟩⟩ := rfl

-- ===========================================================================
-- §6  RCST erase / reconstruct
-- ===========================================================================

/-- The root span for the whole nested buffer. -/
def nestedRoot : Span := ⟨0, 11⟩

/-- `nestedArrayOpenToken.span = ⟨5,1⟩` lies within `nestedRoot = ⟨0,11⟩`. -/
theorem nested_arrayOpen_within :
    nestedArrayOpenToken.span.Within nestedRoot := by decide

/-- Slicing the source at the arrayOpen span yields 0x5B (the `[` byte). -/
theorem nested_arrayOpen_slice :
    nestedBytes.sliceSpan? nestedArrayOpenToken.span =
      some (KBytes.leaf 1 (KBytes.leVal [0x5B])) := rfl

/-- Slicing at the objectClose span yields 0x7D (`}`). -/
theorem nested_objectClose_slice :
    nestedBytes.sliceSpan? nestedObjectCloseToken.span =
      some (KBytes.leaf 1 (KBytes.leVal [0x7D])) := rfl

/-- Full RCST round-trip for the arrayOpen token: erase produces ref ⟨5,1⟩,
and reconstructing from the source recovers the byte slice 0x5B. -/
theorem nested_arrayOpen_roundtrip :
    ∃ erased : RCST Unit Unit,
      tokenErasedRCST nestedRoot nestedArrayOpenToken = some erased ∧
      RCST.reconstruct nestedBytes nestedRoot erased =
        some (.leaf (.supplied nestedArrayOpenToken.span
          (KBytes.leaf 1 (KBytes.leVal [0x5B])))) :=
  ⟨.leaf (.ref ⟨5, 1⟩), rfl, rfl⟩

/-- Full RCST round-trip for the objectClose token: erases to ref ⟨10,1⟩,
reconstructs to 0x7D. -/
theorem nested_objectClose_roundtrip :
    ∃ erased : RCST Unit Unit,
      tokenErasedRCST nestedRoot nestedObjectCloseToken = some erased ∧
      RCST.reconstruct nestedBytes nestedRoot erased =
        some (.leaf (.supplied nestedObjectCloseToken.span
          (KBytes.leaf 1 (KBytes.leVal [0x7D])))) :=
  ⟨.leaf (.ref ⟨10, 1⟩), rfl, rfl⟩

-- ===========================================================================
-- §7  Spaced array: `[ 1 , 2 ]` — trivia gaps and provenance distinction
-- ===========================================================================

-- Exact token spans (whitespace shifts the starts)

/-- arrayOpen at [0,1): first byte of the buffer. -/
theorem spaced_arrayOpen_span : spacedArrayOpenToken.span = ⟨0, 1⟩ := rfl

/-- number "1" at [2,3): byte 1 is a space (0x20). -/
theorem spaced_number1_span : spacedNumber1Token.span = ⟨2, 1⟩ := rfl

/-- comma at [4,5): byte 3 is a space. -/
theorem spaced_comma_span : spacedCommaToken.span = ⟨4, 1⟩ := rfl

/-- number "2" at [6,7): byte 5 is a space. -/
theorem spaced_number2_span : spacedNumber2Token.span = ⟨6, 1⟩ := rfl

/-- arrayClose at [8,9): byte 7 is a space. -/
theorem spaced_arrayClose_span : spacedArrayCloseToken.span = ⟨8, 1⟩ := rfl

-- Trivia gap enumeration: known uncovered regions

/-- Gap between arrayOpen (stops at 1) and number "1" (starts at 2): 1 byte at [1,1). -/
theorem spaced_gap_open_1 :
    triviaGap spacedArrayOpenToken spacedNumber1Token = some ⟨1, 1⟩ := rfl

/-- Gap between number "1" (stops at 3) and comma (starts at 4): 1 byte at [3,1). -/
theorem spaced_gap_1_comma :
    triviaGap spacedNumber1Token spacedCommaToken = some ⟨3, 1⟩ := rfl

/-- Gap between comma (stops at 5) and number "2" (starts at 6): 1 byte at [5,1). -/
theorem spaced_gap_comma_2 :
    triviaGap spacedCommaToken spacedNumber2Token = some ⟨5, 1⟩ := rfl

/-- Gap between number "2" (stops at 7) and arrayClose (starts at 8): 1 byte at [7,1). -/
theorem spaced_gap_2_close :
    triviaGap spacedNumber2Token spacedArrayCloseToken = some ⟨7, 1⟩ := rfl

/-- The four trivia gaps for `[ 1 , 2 ]` as a list of known uncovered regions. -/
theorem spaced_trivia_gaps :
    triviaGaps spacedKTokenList = [⟨1, 1⟩, ⟨3, 1⟩, ⟨5, 1⟩, ⟨7, 1⟩] := rfl

-- Full-token footprint stays Complete (gaps are known uncovered, not unknown)

/-- `tokenListFootprint` on the spaced tokens is **Complete**: every token's
bytes are known.  The trivia gaps are *known uncovered regions*, not unknown
source — they are enumerated by `spaced_trivia_gaps`. -/
theorem spaced_complete_coverage :
    (tokenListFootprint () spacedKTokenList).coverage = .complete := rfl

/-- The hull of the Complete token footprint is [0,9) — the whole buffer.
This hull *spans* trivia bytes 1, 3, 5, 7 but does not *claim* to cover them:
it is a bound, not a coverage assertion.  See `spaced_trivia_gaps` for the
explicit known uncovered regions. -/
theorem spaced_complete_footprint_hull :
    (tokenListFootprint () spacedKTokenList).safeHull = some ⟨(), ⟨0, 9⟩⟩ := rfl

-- AST provenance distinction: Incomplete for a strict inner window

/-! The inner tokens `[number1, comma, number2]` form a strict sub-window that
lacks the array delimiters (`[` and `]`).  Their footprint is **Incomplete**:
the outer delimiter tokens are genuinely unobserved at this provenance level.

Contrast with scalars (§4): `number "1"` has a Complete single-token footprint
because its full source extent is exactly one token.  Incomplete does not mean
"no span known" — it means "this is a subset of a larger observation target". -/

/-- A strict inner window (3 tokens, no delimiters) has **Incomplete** coverage:
the outer `[` and `]` delimiter tokens are absent. -/
theorem spaced_inner_tokens_incomplete :
    (innerTokensFootprint ()
        [spacedNumber1Token, spacedCommaToken, spacedNumber2Token]).coverage = .incomplete := rfl

/-- `safeHull` returns `none` for an Incomplete footprint, preventing the
caller from treating the range as full source coverage. -/
theorem spaced_inner_tokens_no_hull :
    (innerTokensFootprint ()
        [spacedNumber1Token, spacedCommaToken, spacedNumber2Token]).safeHull = none := by
  apply safeHull_incomplete; rfl

/-- The ranges within the Incomplete footprint still record the actual token
extents.  The underlying Complete footprint hull is [2,7): spans [2,3)∪[4,5)∪[6,7). -/
theorem spaced_inner_tokens_ranges_hull :
    (tokenListFootprint ()
        [spacedNumber1Token, spacedCommaToken, spacedNumber2Token]).safeHull
      = some ⟨(), ⟨2, 5⟩⟩ := rfl

-- ===========================================================================
-- §8  Boundary case: empty array `[]`
-- ===========================================================================

/-- arrayOpen spans [0,1). -/
theorem empty_array_open_span : emptyArrayOpenToken.span = ⟨0, 1⟩ := rfl

/-- arrayClose spans [1,2). -/
theorem empty_array_close_span : emptyArrayCloseToken.span = ⟨1, 1⟩ := rfl

/-- Adjacent tokens: `[` ends at 1, `]` begins at 1 — no trivia gap. -/
theorem empty_array_no_gap :
    triviaGap emptyArrayOpenToken emptyArrayCloseToken = none := rfl

/-- The 2-token footprint is Complete. -/
theorem empty_array_footprint_complete :
    (tokenListFootprint () emptyArrayKTokenList).coverage = .complete := rfl

/-- The hull of the 2-token footprint is [0,2) — the full 2-byte buffer. -/
theorem empty_array_footprint_hull :
    (tokenListFootprint () emptyArrayKTokenList).safeHull = some ⟨(), ⟨0, 2⟩⟩ := rfl

/-- Slicing the source at `[` recovers 0x5B. -/
theorem empty_array_open_byte :
    emptyArrayBytes.sliceSpan? emptyArrayOpenToken.span =
      some (KBytes.leaf 1 (KBytes.leVal [0x5B])) := rfl

/-- Slicing the source at `]` recovers 0x5D. -/
theorem empty_array_close_byte :
    emptyArrayBytes.sliceSpan? emptyArrayCloseToken.span =
      some (KBytes.leaf 1 (KBytes.leVal [0x5D])) := rfl

/-- RCST erase / reconstruct for `[` in `[]`.
Root = [0,2); arrayOpen ⟨0,1⟩ erases to ref ⟨offset=0, length=1⟩;
reconstruct recovers 0x5B from the source. -/
theorem empty_array_open_roundtrip :
    tokenErasedRCST ⟨0, 2⟩ emptyArrayOpenToken = some (.leaf (.ref ⟨0, 1⟩)) ∧
    RCST.reconstruct emptyArrayBytes ⟨0, 2⟩ ((.leaf (.ref ⟨0, 1⟩)) : RCST Unit Unit) =
      some (.leaf (.supplied ⟨0, 1⟩ (KBytes.leaf 1 (KBytes.leVal [0x5B])))) :=
  ⟨rfl, rfl⟩

/-- RCST erase / reconstruct for `]` in `[]`.
Root = [0,2); arrayClose ⟨1,1⟩ erases to ref ⟨offset=1, length=1⟩;
reconstruct recovers 0x5D from the source. -/
theorem empty_array_close_roundtrip :
    tokenErasedRCST ⟨0, 2⟩ emptyArrayCloseToken = some (.leaf (.ref ⟨1, 1⟩)) ∧
    RCST.reconstruct emptyArrayBytes ⟨0, 2⟩ ((.leaf (.ref ⟨1, 1⟩)) : RCST Unit Unit) =
      some (.leaf (.supplied ⟨1, 1⟩ (KBytes.leaf 1 (KBytes.leVal [0x5D])))) :=
  ⟨rfl, rfl⟩

-- ===========================================================================
-- §9  ASTObs over ParsedObservation — pipeline-rooted observations
-- ===========================================================================

/-! ## `parsedASTObs`: ASTObs over ParsedObservation

`parsedASTObs : ASTObs ParsedObservation Unit` reads directly from the
wrapper's recorded root span and footprint.

**Honesty policy** (`childCount = none`): locating the root does *not* imply
that descendants are independently located.  An inner-window `ParsedObservation`
(one built with `root = none` and `innerTokensFootprint`) gets `nodeSpan = none`
and `safeHull = none`, demonstrating that incomplete provenance is correctly
propagated.

Consistency between `parseWithObs` and these witnesses is verified by `#guard`
in Witnesses §5 (compiled evaluation). -/

/-- Known-root observation: `{"x":[1,2]}` from the full 9-token KLexed.
`root` is `some ⟨(), ⟨0, 11⟩⟩`; footprint is Complete (`tokenListFootprint`). -/
def nestedParsedObs : ParsedObservation :=
  { value    := nestedValue
  , root     := some ⟨(), ⟨0, 11⟩⟩
  , footprint := tokenListFootprint () nestedKTokenList }

/-- `parsedASTObs.nodeSpan` returns the recorded root span. -/
theorem nestedParsedObs_nodeSpan :
    parsedASTObs.nodeSpan nestedParsedObs = some ⟨0, 11⟩ := rfl

/-- The footprint of the known-root observation is Complete. -/
theorem nestedParsedObs_complete :
    (parsedASTObs.footprint nestedParsedObs).coverage = .complete := rfl

/-- `safeHull` succeeds for the known-root observation. -/
theorem nestedParsedObs_safeHull :
    (parsedASTObs.footprint nestedParsedObs).safeHull = some ⟨(), ⟨0, 11⟩⟩ := rfl

/-- Inner-window observation: `[1, 2]` without outer delimiter tokens.
`root = none` documents that the outer array span is not tracked at this level.
`childCount = none` from `parsedASTObs`: locating the root does **not** imply
locating descendants. -/
def innerParsedObs : ParsedObservation :=
  { value    := spacedValue
  , root     := none
  , footprint := innerTokensFootprint ()
        [spacedNumber1Token, spacedCommaToken, spacedNumber2Token] }

/-- `parsedASTObs.nodeSpan` is `none` for the inner-window observation:
the outer array span is not tracked. -/
theorem innerParsedObs_nodeSpan :
    parsedASTObs.nodeSpan innerParsedObs = none := rfl

/-- `safeHull` returns `none` for the inner-window observation:
Incomplete footprint blocks hull computation. -/
theorem innerParsedObs_no_hull :
    (parsedASTObs.footprint innerParsedObs).safeHull = none := by
  apply safeHull_incomplete; rfl

-- ===========================================================================
-- §10  Tree-level RCST reconstruction from klex output
-- ===========================================================================

/-! ## Tree-level RCST reconstruction

The leaf-level round-trips in §8 show that individual tokens erase and
reconstruct correctly.  Here we lift that to a full 2-leaf node tree for
`[]`, constructing the erased tree once and recovering both byte slices in
one `RCST.reconstruct` call.

`emptyArrayErasedTree` is the erased `RCST Unit Unit` tree with:
* a root node annotated with `Unit`, absolute span `⟨0, 2⟩`
* two ref-leaf children at relative offsets `⟨0, 1⟩` and `⟨1, 1⟩`

The token positions are consistent with `klex emptyArrayBytes` verified in
Witnesses §4 (`#guard ... == some emptyArrayKTokenList`). -/

/-- Erased RCST tree for `[]`: root node with two ref-leaf children. -/
def emptyArrayErasedTree : RCST Unit Unit :=
  .node () ⟨0, 2⟩ [.leaf (.ref ⟨0, 1⟩), .leaf (.ref ⟨1, 1⟩)]

/-- Reconstructing the full erased tree from `emptyArrayBytes` recovers
both token byte slices in one call: `[` (0x5B) at [0,1) and `]` (0x5D)
at [1,2).  This is a tree-level witness; compare with `empty_array_open_roundtrip`
(§8) which reconstructs each leaf separately. -/
theorem emptyArray_tree_reconstruct :
    RCST.reconstruct emptyArrayBytes ⟨0, 2⟩ emptyArrayErasedTree =
      some (.node () ⟨0, 2⟩
        [.leaf (.supplied ⟨0, 1⟩ (KBytes.leaf 1 (KBytes.leVal [0x5B]))),
         .leaf (.supplied ⟨1, 1⟩ (KBytes.leaf 1 (KBytes.leVal [0x5D])))]) := rfl

end Silmaril.Formats.JsonDemo.KFootprint

end
