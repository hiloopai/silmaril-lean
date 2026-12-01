module

/-! Byte lexer for the RFC 8259 JSON demo. Diagnostics use zero-based byte offsets. -/

@[expose] public section

namespace Silmaril.Formats.JsonDemo

inductive TokenKind where
  | null
  | bool (value : Bool)
  | string (value : String)
  | number (spelling : String)
  | arrayOpen | arrayClose | objectOpen | objectClose | comma | colon
  deriving BEq, Repr

structure Token where
  kind : TokenKind
  offset : Nat
  deriving BEq, Repr

/-- Significant tokens and the offset of EOF, including any final whitespace. -/
structure Lexed where
  tokens : List Token
  endOffset : Nat
  deriving BEq, Repr

/-- One whitespace byte outside a lexeme, or one significant token. -/
inductive Piece where
  | whitespace (byte : UInt8) (offset : Nat)
  | significant (token : Token)
  deriving BEq, Repr

def Piece.toToken : Piece → Option Token
  | .whitespace _ _ => none
  | .significant token => some token

/-- Pieces in source order, with the offset of EOF. -/
structure Scanned where
  pieces : List Piece
  endOffset : Nat
  deriving BEq, Repr

/-- Drop whitespace pieces while retaining significant tokens and the original EOF. -/
def Scanned.significant (input : Scanned) : Lexed :=
  ⟨input.pieces.filterMap Piece.toToken, input.endOffset⟩

inductive LexErrorKind where
  | unexpectedByte
  | invalidLiteral
  | invalidNumber
  | invalidTokenBoundary
  | unterminatedString
  | unescapedControl
  | invalidEscape
  | invalidUnicodeEscape
  | unpairedSurrogate
  | invalidUtf8
  | fuelExhausted
  deriving BEq, Repr

structure LexError where
  kind : LexErrorKind
  offset : Nat
  deriving BEq, Repr

namespace Internal

structure Cursor where
  bytes : List UInt8
  offset : Nat

def Cursor.peek (input : Cursor) : Option Nat :=
  input.bytes.head?.map UInt8.toNat

/-- Callers advance only after recognizing this many bytes. -/
def Cursor.advance (input : Cursor) (count : Nat) : Cursor :=
  ⟨input.bytes.drop count, input.offset + count⟩

def Cursor.fail {α : Type} (input : Cursor) (kind : LexErrorKind) : Except LexError α :=
  .error ⟨kind, input.offset⟩

def whitespace : Nat → Bool
  | 0x20 | 0x09 | 0x0A | 0x0D => true
  | _ => false

def punctuation : Nat → Option TokenKind
  | 0x5B => some .arrayOpen
  | 0x5D => some .arrayClose
  | 0x7B => some .objectOpen
  | 0x7D => some .objectClose
  | 0x2C => some .comma
  | 0x3A => some .colon
  | _ => none

def checkBoundary (input : Cursor) : Except LexError Unit := do
  if let some b := input.peek then
    unless whitespace b || (punctuation b).isSome do
      input.fail .invalidTokenBoundary

def readLiteral (kind : TokenKind) : List Nat → Cursor → Except LexError (TokenKind × Cursor)
  | [], input => .ok (kind, input)
  | b :: bs, input =>
    if input.peek == some b then readLiteral kind bs (input.advance 1)
    else input.fail .invalidLiteral

def digit (b : Nat) : Bool := 0x30 ≤ b && b ≤ 0x39

def skipDigits : List UInt8 → Nat → Cursor
  | [], offset => ⟨[], offset⟩
  | b :: bs, offset =>
    if digit b.toNat then skipDigits bs (offset + 1) else ⟨b :: bs, offset⟩

def requireDigits (input : Cursor) : Except LexError Cursor :=
  let rest := skipDigits input.bytes input.offset
  if rest.offset == input.offset then input.fail .invalidNumber else .ok rest

def readInteger (input : Cursor) : Except LexError Cursor := do
  let input := if input.peek == some 0x2D then input.advance 1 else input
  if input.peek == some 0x30 then
    let rest := input.advance 1
    if (rest.peek.map digit).getD false then rest.fail .invalidNumber else pure rest
  else requireDigits input

def readNumber (input : Cursor) : Except LexError (TokenKind × Cursor) := do
  let mut rest ← readInteger input
  if rest.peek == some 0x2E then
    rest ← requireDigits (rest.advance 1)
  if rest.peek == some 0x65 || rest.peek == some 0x45 then
    rest := rest.advance 1
    if rest.peek == some 0x2B || rest.peek == some 0x2D then
      rest := rest.advance 1
    rest ← requireDigits rest
  let spelling := (input.bytes.take (rest.offset - input.offset)).map
    (fun b => Char.ofNat b.toNat)
  pure (.number (String.ofList spelling), rest)

def hexDigit (b : Nat) : Option Nat :=
  if digit b then some (b - 0x30)
  else if 0x41 ≤ b && b ≤ 0x46 then some (b - 0x41 + 10)
  else if 0x61 ≤ b && b ≤ 0x66 then some (b - 0x61 + 10)
  else none

def readHex : Nat → Nat → Cursor → Except LexError (Nat × Cursor)
  | 0, code, input => .ok (code, input)
  | n + 1, code, input =>
    match input.peek.bind hexDigit with
    | some d => readHex n (16 * code + d) (input.advance 1)
    | none => input.fail .invalidUnicodeEscape

def readUnicodeEscape (escape : Cursor) (input : Cursor) :
    Except LexError (Char × Cursor) := do
  let (code, rest) ← readHex 4 0 input
  if 0xD800 ≤ code && code ≤ 0xDBFF then
    unless rest.peek == some 0x5C && (rest.advance 1).peek == some 0x75 do
      escape.fail .unpairedSurrogate
    let (low, rest) ← readHex 4 0 (rest.advance 2)
    unless 0xDC00 ≤ low && low ≤ 0xDFFF do
      escape.fail .unpairedSurrogate
    let scalar := 0x10000 + (code - 0xD800) * 0x400 + (low - 0xDC00)
    pure (Char.ofNat scalar, rest)
  else if 0xDC00 ≤ code && code ≤ 0xDFFF then
    escape.fail .unpairedSurrogate
  else pure (Char.ofNat code, rest)

def simpleEscape : Nat → Option Char
  | 0x22 => some '"'
  | 0x5C => some '\\'
  | 0x2F => some '/'
  | 0x62 => some (Char.ofNat 8)
  | 0x66 => some (Char.ofNat 12)
  | 0x6E => some '\n'
  | 0x72 => some '\r'
  | 0x74 => some '\t'
  | _ => none

def readEscape (escape : Cursor) : Except LexError (Char × Cursor) :=
  let input := escape.advance 1
  if input.peek == some 0x75 then
    readUnicodeEscape escape (input.advance 1)
  else
    match input.peek.bind simpleEscape with
    | some c => .ok (c, input.advance 1)
    | none => input.fail .invalidEscape

/-- Reuse Lean's scalar decoder with bounded lookahead on the byte list. -/
def readUtf8 (input : Cursor) : Except LexError (Char × Cursor) :=
  match ((input.bytes.take 4).toByteArray).utf8DecodeChar? 0 with
  | some c => .ok (c, input.advance c.utf8Size)
  | none => input.fail .invalidUtf8

def readString : Nat → Cursor → List Char → Except LexError (TokenKind × Cursor)
  | 0, input, _ => input.fail .fuelExhausted
  | fuel + 1, input, chars => do
    match input.peek with
    | none => input.fail .unterminatedString
    | some 0x22 => pure (.string (String.ofList chars.reverse), input.advance 1)
    | some b =>
      if b < 0x20 then input.fail .unescapedControl
      else
        let (c, rest) ←
          if b == 0x5C then readEscape input
          else if b < 0x80 then pure (Char.ofNat b, input.advance 1)
          else readUtf8 input
        readString fuel rest (c :: chars)

def readScalar (fuel : Nat) (b : Nat) (input : Cursor) :
    Except LexError (TokenKind × Cursor) := do
  let result ← match b with
    | 0x22 => readString fuel (input.advance 1) []
    | 0x6E => readLiteral .null [0x75, 0x6C, 0x6C] (input.advance 1)
    | 0x74 => readLiteral (.bool true) [0x72, 0x75, 0x65] (input.advance 1)
    | 0x66 => readLiteral (.bool false) [0x61, 0x6C, 0x73, 0x65] (input.advance 1)
    | _ => if b == 0x2D || digit b then readNumber input else input.fail .unexpectedByte
  checkBoundary result.2
  pure result

/-- Dispatch at a non-whitespace byte. Scalars check their boundary on the original suffix. -/
def readLexeme (fuel : Nat) (b : UInt8) (input : Cursor) : Except LexError (TokenKind × Cursor) :=
  match punctuation b.toNat with
  | some kind => .ok (kind, input.advance 1)
  | none => readScalar fuel b.toNat input

def lexLoop : Nat → Cursor → List Token → Except LexError Lexed
  | 0, input, _ => input.fail .fuelExhausted
  | fuel + 1, input, tokens => do
    match input.bytes.head? with
    | none => pure ⟨tokens.reverse, input.offset⟩
    | some b =>
      if whitespace b.toNat then lexLoop fuel (input.advance 1) tokens
      else
        let (kind, rest) ← readLexeme fuel b input
        lexLoop fuel rest (⟨kind, input.offset⟩ :: tokens)

def scanLoop : Nat → Cursor → List Piece → Except LexError Scanned
  | 0, input, _ => input.fail .fuelExhausted
  | fuel + 1, input, pieces => do
    match input.bytes.head? with
    | none => pure ⟨pieces.reverse, input.offset⟩
    | some b =>
      if whitespace b.toNat then
        scanLoop fuel (input.advance 1) (.whitespace b input.offset :: pieces)
      else
        let (kind, rest) ← readLexeme fuel b input
        scanLoop fuel rest (.significant ⟨kind, input.offset⟩ :: pieces)

end Internal

/-- Scan the original bytes into whitespace and significant pieces, including their starts and EOF. -/
def scan (bytes : List UInt8) : Except LexError Scanned :=
  Internal.scanLoop (bytes.length + 1) ⟨bytes, 0⟩ []

/-- Lex every byte, retaining token starts and the EOF offset. Strings contain
Unicode scalar values and numbers retain their validated original spellings. -/
def lex (bytes : List UInt8) : Except LexError Lexed :=
  Internal.lexLoop (bytes.length + 1) ⟨bytes, 0⟩ []

end Silmaril.Formats.JsonDemo

end
