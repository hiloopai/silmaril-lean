module

public import Silmaril.Formats.JsonDemo.Lexer.Defs
public import Silmaril.Prelude.Bytes.Defs
public import Silmaril.Prelude.Span.Defs
public import Silmaril.Prelude.Tokens.Defs

/-! KBytes-backed JSON lexer with exact half-open byte spans per token.

This module provides the same lexical analysis as `JsonDemo.Lexer.Defs` but
reads bytes from a `KBytes` tree via `KBytes.get?` and annotates each
significant token with its exact `Span` — the half-open byte range
`[start, stop)` derived directly from the cursor position before and after
consuming the token's bytes, without inferring ends from subsequent starts.

Shared types (`TokenKind`, `LexErrorKind`, `LexError`) come from
`JsonDemo.Lexer.Defs` via its public import.  Pure helpers that are not
cursor-specific (`whitespace`, `punctuation`, `digit`, `hexDigit`,
`simpleEscape`) are reused from `Silmaril.Formats.JsonDemo.Internal` without
duplication.

Conversions:

* `KBytes → List UInt8`: `kbytes.toList` (O(n), materialises the tree).
* `List UInt8 → KBytes`: `KBytes.ofList` / `KBytes.canon`.
* The two lexers agree on significant-token kinds and start offsets
  (see `Silmaril.Formats.JsonDemo.KLexer.Tests`). -/

@[expose] public section

namespace Silmaril.Formats.JsonDemo

open Silmaril

/-- A token with its half-open byte span `[span.start, span.stop)`. -/
structure KToken where
  kind  : TokenKind
  span  : Span
  deriving BEq, Repr

namespace KToken

/-- The start byte (inclusive). -/
def start (t : KToken) : Nat := t.span.start

/-- The exclusive end byte. Emitted directly from the consuming cursor position. -/
def stop (t : KToken) : Nat := t.span.stop

end KToken

/-- Significant tokens as a counted tree and the EOF offset. -/
structure KLexed where
  tokens    : KTokens KToken
  endOffset : Nat

namespace KLexed

def toList (kl : KLexed) : List KToken := kl.tokens.toList

/-- Project to the original `Lexed` layout (token start only, no stop). -/
def toLexed (kl : KLexed) : Lexed :=
  { tokens    := kl.toList.map fun t => ⟨t.kind, t.start⟩
    endOffset := kl.endOffset }

end KLexed

-- ---------------------------------------------------------------------------
-- KCursor: a position in a KBytes buffer
-- ---------------------------------------------------------------------------

namespace Internal

/-- A position inside a `KBytes` buffer.  `offset` ranges over `[0, kbytes.len]`. -/
structure KCursor where
  kbytes : KBytes
  offset : Nat

/-- Peek at the byte at `offset`, or `none` at EOF. -/
def KCursor.peek (c : KCursor) : Option Nat :=
  c.kbytes.get? c.offset |>.map UInt8.toNat

/-- Advance the cursor by `count` bytes. -/
def KCursor.advance (c : KCursor) (count : Nat) : KCursor :=
  { c with offset := c.offset + count }

/-- Raise a lexical error anchored at the current offset. -/
def KCursor.fail {α : Type} (c : KCursor) (kind : LexErrorKind) : Except LexError α :=
  .error ⟨kind, c.offset⟩

/-- Collect the bytes in `[from, c.offset)` as a `String` of `Char` codepoints ≤ 127. -/
def KCursor.asciiSpelling (c : KCursor) (from_ : Nat) : String :=
  String.ofList
    (List.range (c.offset - from_) |>.map fun i =>
      Char.ofNat (c.kbytes.byte (from_ + i)))

-- ---------------------------------------------------------------------------
-- Token boundary check and literal readers (shared logic, KCursor version)
-- ---------------------------------------------------------------------------

def kCheckBoundary (c : KCursor) : Except LexError Unit := do
  if let some b := c.peek then
    unless whitespace b || (punctuation b).isSome do
      c.fail .invalidTokenBoundary

def kReadLiteral (kind : TokenKind) : List Nat → KCursor → Except LexError (TokenKind × KCursor)
  | [], c       => .ok (kind, c)
  | b :: bs, c  =>
    if c.peek == some b then kReadLiteral kind bs (c.advance 1)
    else c.fail .invalidLiteral

-- ---------------------------------------------------------------------------
-- Number reader (KCursor version)
-- ---------------------------------------------------------------------------

/-- Skip consecutive digit bytes bounded by the remaining buffer length.
Fuel is `c.kbytes.len - c.offset + 1`; at most that many digits can remain. -/
def kSkipDigitsAux : Nat → KCursor → KCursor
  | 0,     c => c
  | n + 1, c => match c.peek with
    | some b => if digit b then kSkipDigitsAux n (c.advance 1) else c
    | none   => c

def kSkipDigits (c : KCursor) : KCursor :=
  kSkipDigitsAux (c.kbytes.len - c.offset + 1) c

def kRequireDigits (c : KCursor) : Except LexError KCursor :=
  let rest := kSkipDigits c
  if rest.offset == c.offset then c.fail .invalidNumber else .ok rest

def kReadInteger (c : KCursor) : Except LexError KCursor := do
  let c := if c.peek == some 0x2D then c.advance 1 else c
  if c.peek == some 0x30 then
    let rest := c.advance 1
    if (rest.peek.map digit).getD false then rest.fail .invalidNumber else pure rest
  else kRequireDigits c

def kReadNumber (start : KCursor) : Except LexError (TokenKind × KCursor) := do
  let mut rest ← kReadInteger start
  if rest.peek == some 0x2E then
    rest ← kRequireDigits (rest.advance 1)
  if rest.peek == some 0x65 || rest.peek == some 0x45 then
    rest := rest.advance 1
    if rest.peek == some 0x2B || rest.peek == some 0x2D then
      rest := rest.advance 1
    rest ← kRequireDigits rest
  pure (.number (rest.asciiSpelling start.offset), rest)

-- ---------------------------------------------------------------------------
-- Hex and unicode escape readers (KCursor version)
-- ---------------------------------------------------------------------------

def kReadHex : Nat → Nat → KCursor → Except LexError (Nat × KCursor)
  | 0, code, c     => .ok (code, c)
  | n + 1, code, c =>
    match c.peek.bind hexDigit with
    | some d => kReadHex n (16 * code + d) (c.advance 1)
    | none   => c.fail .invalidUnicodeEscape

def kReadUnicodeEscape (escape : KCursor) (c : KCursor) :
    Except LexError (Char × KCursor) := do
  let (code, rest) ← kReadHex 4 0 c
  if 0xD800 ≤ code && code ≤ 0xDBFF then
    unless rest.peek == some 0x5C && (rest.advance 1).peek == some 0x75 do
      escape.fail .unpairedSurrogate
    let (low, rest) ← kReadHex 4 0 (rest.advance 2)
    unless 0xDC00 ≤ low && low ≤ 0xDFFF do
      escape.fail .unpairedSurrogate
    let scalar := 0x10000 + (code - 0xD800) * 0x400 + (low - 0xDC00)
    pure (Char.ofNat scalar, rest)
  else if 0xDC00 ≤ code && code ≤ 0xDFFF then
    escape.fail .unpairedSurrogate
  else pure (Char.ofNat code, rest)

def kReadEscape (escape : KCursor) : Except LexError (Char × KCursor) :=
  let c := escape.advance 1
  if c.peek == some 0x75 then
    kReadUnicodeEscape escape (c.advance 1)
  else
    match c.peek.bind simpleEscape with
    | some ch => .ok (ch, c.advance 1)
    | none    => c.fail .invalidEscape

-- ---------------------------------------------------------------------------
-- UTF-8 scalar decoder (KCursor version)
-- ---------------------------------------------------------------------------

/-- Decode one UTF-8 scalar using at most four bytes from the KBytes buffer.
Only bytes in `[c.offset, c.kbytes.len)` are sliced; no out-of-bounds reads. -/
def kReadUtf8 (c : KCursor) : Except LexError (Char × KCursor) :=
  let width := min 4 (c.kbytes.len - c.offset)
  let slice := c.kbytes.slice c.offset width
  match (slice.toByteArray.utf8DecodeChar? 0) with
  | some ch => .ok (ch, c.advance ch.utf8Size)
  | none    => c.fail .invalidUtf8

-- ---------------------------------------------------------------------------
-- String reader (KCursor version)
-- ---------------------------------------------------------------------------

def kReadString : Nat → KCursor → List Char → Except LexError (TokenKind × KCursor)
  | 0, c, _      => c.fail .fuelExhausted
  | n + 1, c, cs => do
    match c.peek with
    | none        => c.fail .unterminatedString
    | some 0x22   => pure (.string (String.ofList cs.reverse), c.advance 1)
    | some b      =>
      if b < 0x20 then c.fail .unescapedControl
      else
        let (ch, rest) ←
          if b == 0x5C then kReadEscape c
          else if b < 0x80 then pure (Char.ofNat b, c.advance 1)
          else kReadUtf8 c
        kReadString n rest (ch :: cs)

-- ---------------------------------------------------------------------------
-- Single-token dispatch (KCursor version)
-- ---------------------------------------------------------------------------

def kReadScalar (fuel : Nat) (b : Nat) (c : KCursor) :
    Except LexError (TokenKind × KCursor) := do
  let result ← match b with
    | 0x22 => kReadString fuel (c.advance 1) []
    | 0x6E => kReadLiteral .null  [0x75, 0x6C, 0x6C] (c.advance 1)
    | 0x74 => kReadLiteral (.bool true)  [0x72, 0x75, 0x65] (c.advance 1)
    | 0x66 => kReadLiteral (.bool false) [0x61, 0x6C, 0x73, 0x65] (c.advance 1)
    | _    => if b == 0x2D || digit b then kReadNumber c else c.fail .unexpectedByte
  kCheckBoundary result.2
  pure result

-- ---------------------------------------------------------------------------
-- Main lex loop
-- ---------------------------------------------------------------------------

def kLexLoop : Nat → KCursor → KTokens KToken → Except LexError KLexed
  | 0, c, _      => c.fail .fuelExhausted
  | n + 1, c, ts => do
    match c.peek with
    | none   => pure ⟨ts, c.offset⟩
    | some b =>
      if whitespace b then kLexLoop n (c.advance 1) ts
      else
        -- Record start before consuming any bytes.
        let tokenStart := c.offset
        let (kind, rest) ← match punctuation b with
          | some kind => pure (kind, c.advance 1)
          | none      => kReadScalar n b c
        -- stop comes directly from the post-consumption cursor position.
        let span : Span := ⟨tokenStart, rest.offset - tokenStart⟩
        kLexLoop n rest (ts.push ⟨kind, span⟩)

end Internal

-- ---------------------------------------------------------------------------
-- Public entry point
-- ---------------------------------------------------------------------------

/-- Lex a `KBytes` buffer.  Returns significant tokens with exact half-open byte
spans and the EOF offset.  Strings contain Unicode scalars; numbers retain
their original validated spellings.

The span of each token is `[span.start, span.stop)` where both boundaries are
read directly from the `KCursor` before and after consuming the token's bytes.
Whitespace is skipped and not represented in the token sequence. -/
def klex (kbytes : KBytes) : Except LexError KLexed :=
  Internal.kLexLoop (kbytes.len + 1) ⟨kbytes, 0⟩ KTokens.empty

/-- Convenience wrapper: lex a `List UInt8` via the KBytes path.
Canonical-packs the bytes into a single leaf for O(1) access per byte. -/
def klexBytes (bytes : List UInt8) : Except LexError KLexed :=
  klex (KBytes.leaf bytes.length (KBytes.leVal bytes))

end Silmaril.Formats.JsonDemo

end
