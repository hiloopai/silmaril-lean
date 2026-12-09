module

public import Silmaril.Prelude.Bytes.Defs
public import Silmaril.Prelude.Bytes.Like

/-! # Checked byte-literal frontend and total byte-carrier construction

This module defines the pure, kernel-checked frontend for Silmaril's byte literal syntax
(`b"..."`, exposed as scoped syntax in `Silmaril.Prelude.Bytes.Literal.Syntax`) together
with canonical `KBytes.ofList` and the opt-in `OfBytes` construction class.

## Escape grammar (single user-visible escape layer)

Inside the outer double quotes of `b"..."`:

* `\"` produces `0x22` (literal double quote).
* `\\` produces `0x5C` (literal backslash).
* `\xHH` consumes **exact two** hexadecimal digits (`0–9`, `a–f`, `A–F`) and produces the
  single raw byte `0xHH` (including `\x00` for NUL and `\xFF` for `255`). Following digits
  are literal ASCII characters, so `\x000` parses as `[0x00, 0x30]`.
* Any other unescaped character `c` (neither `"` nor `\`) is encoded via `String.utf8EncodeChar`:
  ASCII characters (`c.toNat < 0x80`) produce one byte, and raw non-ASCII Unicode characters
  produce their UTF-8 byte sequence (e.g. `ÿ` produces `[0xC3, 0xBF]`, distinct from
  `\xFF` = `[0xFF]`).
* Every other escape sequence — including `\0`, `\n`, `\r`, `\t`, `\'`, `\uHHHH`, string gaps
  `\<newline>`, truncated `\x` / `\xH`, and non-hex digits — is rejected with a `ParseError`.

## Typed construction (`OfBytes`)

`OfBytes α` witnesses a **total**, sound construction `List UInt8 → α` tied to
`BytesLike.denote`. Only surjective byte carriers whose byte domain is all of `List UInt8`
can implement `OfBytes`; partial carriers whose domain is a proper subset of `List UInt8`
cannot satisfy `sound` and therefore have no blanket total instance.
-/

@[expose] public section

namespace Silmaril

namespace KBytes

/-- Default chunk size (4 KiB) for canonical `KBytes` trees built from byte lists,
matching `Silmaril.KBytes.Elab.chunkSize`. -/
def defaultChunkSize : Nat := 4096

/-- Helper for `chunksOfList` with explicit fuel so kernel reduction is structural. -/
def chunksOfListAux (c : Nat) : Nat → List UInt8 → List Nat
  | 0, _ => []
  | _, [] => []
  | fuel + 1, bs => KBytes.leVal (bs.take c) :: chunksOfListAux c fuel (bs.drop c)

/-- Split `bs` into chunks of at most `c` bytes, packing each chunk little-endian with
`KBytes.leVal`. Returns `[]` when `c = 0`. -/
def chunksOfList (c : Nat) (bs : List UInt8) : List Nat :=
  if c = 0 then [] else chunksOfListAux c bs.length bs

/-- Canonical well-formed `KBytes` tree holding the exact bytes of `bs` (4 KiB chunks).
For `bs = []` this reduces to `KBytes.empty`; for `0 < bs.length ≤ 4096` it reduces to
`KBytes.leaf bs.length (KBytes.leVal bs)`. -/
def ofList (bs : List UInt8) : KBytes :=
  ofChunks defaultChunkSize bs.length (chunksOfList defaultChunkSize bs)

end KBytes

namespace ByteLiteral

/-- Structured error returned by the checked byte-literal frontend. -/
inductive ParseError where
  /-- The raw literal token is not delimited by outer double quotes (e.g. `r"..."`). -/
  | missingQuotes
  /-- An unescaped `"` appeared inside the literal body. -/
  | unescapedQuote (pos : Nat)
  /-- A trailing `\` appeared at the end of the literal body. -/
  | danglingBackslash (pos : Nat)
  /-- `\x` was followed by fewer than two characters. -/
  | incompleteHexEscape (pos : Nat)
  /-- A character inside `\xHH` was not an ASCII hex digit (`0-9`, `a-f`, `A-F`). -/
  | invalidHexDigit (pos : Nat) (char : Char)
  /-- An unsupported escape sequence `\c` (such as `\0`, `\n`, `\u`, or a string gap). -/
  | unsupportedEscape (pos : Nat) (char : Char)
  deriving DecidableEq, Repr

/-- Human-readable diagnostic for a `ParseError`. -/
def ParseError.message : ParseError → String
  | .missingQuotes =>
    "byte literal must be a quoted string literal `b\"...\"` (raw strings `r\"...\"` are not allowed)"
  | .unescapedQuote pos =>
    s!"unescaped `\"` in byte literal at character offset {pos}; use `\\\"`"
  | .danglingBackslash pos =>
    s!"trailing `\\` at end of byte literal at character offset {pos}; use `\\\\`"
  | .incompleteHexEscape pos =>
    s!"incomplete hex escape at character offset {pos}; `\\xHH` requires exactly two hex digits"
  | .invalidHexDigit pos c =>
    s!"invalid hex digit `{c}` in `\\xHH` escape at character offset {pos}; expected `0-9`, `a-f`, or `A-F`"
  | .unsupportedEscape pos '0' =>
    s!"unsupported escape `\\0` at character offset {pos}; write the zero byte as `\\x00`"
  | .unsupportedEscape pos 'n' =>
    s!"unsupported escape `\\n` at character offset {pos}; write LF explicitly as `\\x0A`"
  | .unsupportedEscape pos 'r' =>
    s!"unsupported escape `\\r` at character offset {pos}; write CR explicitly as `\\x0D`"
  | .unsupportedEscape pos 't' =>
    s!"unsupported escape `\\t` at character offset {pos}; write TAB explicitly as `\\x09`"
  | .unsupportedEscape pos '\'' =>
    s!"unsupported escape `\\'` at character offset {pos}; write a literal `'` or `\\x27`"
  | .unsupportedEscape pos 'u' =>
    s!"unsupported escape `\\u` at character offset {pos}; use `\\xHH` for raw bytes or literal UTF-8 characters"
  | .unsupportedEscape pos '\n' =>
    s!"unsupported string-gap escape `\\<newline>` at character offset {pos}; only `\\\"`, `\\\\`, and `\\xHH` are allowed"
  | .unsupportedEscape pos c =>
    s!"unsupported escape `\\{c}` at character offset {pos}; only `\\\"`, `\\\\`, and `\\xHH` are allowed"

instance : ToString ParseError := ⟨ParseError.message⟩

/-- Decode one ASCII hexadecimal digit (`0-9`, `a-f`, `A-F`) to its nibble value `0..15`. -/
def hexNibble? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Upper-case ASCII hexadecimal digit for the low nibble `n % 16`. -/
def hexDigitUpper (n : Nat) : Char :=
  let d := n % 16
  if d < 10 then Char.ofNat ('0'.toNat + d) else Char.ofNat ('A'.toNat + (d - 10))

/-- Parse the inner character list of a byte literal (without outer double quotes). -/
def parseChars (pos : Nat) : List Char → Except ParseError (List UInt8)
  | [] => .ok []
  | '"' :: _ => .error (.unescapedQuote pos)
  | '\\' :: [] => .error (.danglingBackslash pos)
  | '\\' :: '"' :: rest => do
    let tail ← parseChars (pos + 2) rest
    pure ((0x22 : UInt8) :: tail)
  | '\\' :: '\\' :: rest => do
    let tail ← parseChars (pos + 2) rest
    pure ((0x5C : UInt8) :: tail)
  | '\\' :: 'x' :: h1 :: h2 :: rest =>
    match hexNibble? h1 with
    | none => .error (.invalidHexDigit (pos + 2) h1)
    | some hi =>
      match hexNibble? h2 with
      | none => .error (.invalidHexDigit (pos + 3) h2)
      | some lo => do
        let tail ← parseChars (pos + 4) rest
        pure (UInt8.ofNat (hi * 16 + lo) :: tail)
  | '\\' :: 'x' :: _ => .error (.incompleteHexEscape pos)
  | '\\' :: c :: _ => .error (.unsupportedEscape pos c)
  | c :: rest => do
    let tail ← parseChars (pos + 1) rest
    pure (String.utf8EncodeChar c ++ tail)

/-- Parse the unquoted body of a byte literal into exact octets. -/
def parseBody (body : String) : Except ParseError (List UInt8) :=
  parseChars 0 body.toList

/-- Strip outer double quotes `"..."` from a raw source token. Rejects raw string literals
(`r"..."`) and unquoted inputs. -/
def stripOuterQuotes? : List Char → Option (List Char)
  | '"' :: rest =>
    match rest.reverse with
    | '"' :: revInner => some revInner.reverse
    | _ => none
  | _ => none

/-- Checked frontend for a raw quoted `str` token (`"..."`): strips outer quotes and parses
the body with `parseChars`. Shared directly by the `b"..."` elaborator. -/
def parseRawLit (raw : String) : Except ParseError (List UInt8) :=
  match stripOuterQuotes? raw.toList with
  | none => .error .missingQuotes
  | some inner => parseChars 0 inner

/-- Render a byte list as `\xHH` escape characters (canonical all-hex body). -/
def renderHexChars : List UInt8 → List Char
  | [] => []
  | b :: bs =>
    '\\' :: 'x' :: hexDigitUpper (b.toNat / 16) :: hexDigitUpper (b.toNat % 16) :: renderHexChars bs

/-- Render a byte list as an all-hex byte-literal body (`\xHH...`). -/
def renderHex (bs : List UInt8) : String :=
  String.ofList (renderHexChars bs)

universe u

/-- Total, sound construction of a byte carrier from an arbitrary finite byte list.

Only surjective byte carriers whose `BytesLike.denote` image is all of `List UInt8` can
implement `OfBytes`. Partial carriers (such as checked ASCII or validated UTF-8) cannot
satisfy `sound` and must not receive a blanket total instance. -/
class OfBytes (α : Type u) [BytesLike α] where
  /-- Construct a value of `α` denoting the exact byte list `bs`. -/
  ofBytes : List UInt8 → α
  /-- Soundness: `ofBytes bs` denotes `bs` under `BytesLike`. -/
  sound : ∀ bs : List UInt8, BytesLike.denote (ofBytes bs) bs

@[default_instance]
instance : OfBytes ByteArray where
  ofBytes bs := ByteArray.mk ⟨bs⟩
  sound _ := rfl

instance : OfBytes (List UInt8) where
  ofBytes := id
  sound _ := rfl

end ByteLiteral

end Silmaril
