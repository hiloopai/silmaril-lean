module

public import Silmaril.Formats.Css.Decode.Labels.Defs

/-! # From the bytes of a stylesheet to CSS code points

CSS Syntax Level 3 §3.2 decodes a stylesheet's bytes with a fallback encoding,
and §3.3 filters the resulting code points. This module implements both for the
encodings it supports:

* a UTF-8 byte order mark selects UTF-8 and is removed (Encoding Standard
  "decode", BOM sniffing);
* otherwise an `@charset "label";` prefix within the first 1024 bytes, in the
  exact byte form of §3.2, names the fallback; UTF-16 labels mean UTF-8 (§3.2);
  a label the Encoding Standard does not know is ignored;
* otherwise the fallback is UTF-8 (no transport label and no environment
  encoding are supplied).

UTF-8 is decoded with the Encoding Standard's UTF-8 decoder, which replaces
each maximal ill-formed subsequence by U+FFFD; decoding never fails.

`sniff` returns `.error` for a UTF-16 byte order mark and for an `@charset` label
of any other Encoding Standard encoding (legacy single- and multi-byte
encodings, `replacement`, `x-user-defined`). Those decoders are not implemented,
so the byte adapters are partial exactly there.
-/

@[expose] public section

namespace Silmaril.Formats.Css.Decode

abbrev Bytes := List UInt8

/-- Why a stylesheet's bytes were not decoded. -/
inductive Unsupported where
  /-- A UTF-16BE (`FE FF`) or UTF-16LE (`FF FE`) byte order mark. -/
  | utf16Bom
  /-- An `@charset` label naming an encoding other than UTF-8 or UTF-16. -/
  | encoding (label name : String)
  deriving Repr, DecidableEq, Inhabited

/-! ## The Encoding Standard UTF-8 decoder -/

def inRange (lo hi b : UInt8) : Bool := lo ≤ b && b ≤ hi

def scalar (n : Nat) : Char := Char.ofNat n

def cbits (b : UInt8) : Nat := (b &&& 0x3F).toNat

/-- Decode one code point from a lead byte and the bytes after it. Ill-formed
    input yields U+FFFD; the byte that broke a sequence is not consumed, as in the
    Encoding Standard's UTF-8 decoder ("prepend byte to stream"). -/
def decodeOne (b : UInt8) (rest : Bytes) : Char × Bytes :=
  if b < 0x80 then (scalar b.toNat, rest)
  else if inRange 0xC2 0xDF b then
    match rest with
    | c1 :: r1 =>
        if inRange 0x80 0xBF c1 then (scalar ((b &&& 0x1F).toNat * 64 + cbits c1), r1)
        else ('�', rest)
    | [] => ('�', [])
  else if inRange 0xE0 0xEF b then
    let lo : UInt8 := if b == 0xE0 then 0xA0 else 0x80
    let hi : UInt8 := if b == 0xED then 0x9F else 0xBF
    match rest with
    | c1 :: r1 =>
        if inRange lo hi c1 then
          match r1 with
          | c2 :: r2 =>
              if inRange 0x80 0xBF c2 then
                (scalar ((b &&& 0x0F).toNat * 4096 + cbits c1 * 64 + cbits c2), r2)
              else ('�', r1)
          | [] => ('�', [])
        else ('�', rest)
    | [] => ('�', [])
  else if inRange 0xF0 0xF4 b then
    let lo : UInt8 := if b == 0xF0 then 0x90 else 0x80
    let hi : UInt8 := if b == 0xF4 then 0x8F else 0xBF
    match rest with
    | c1 :: r1 =>
        if inRange lo hi c1 then
          match r1 with
          | c2 :: r2 =>
              if inRange 0x80 0xBF c2 then
                match r2 with
                | c3 :: r3 =>
                    if inRange 0x80 0xBF c3 then
                      (scalar ((b &&& 0x07).toNat * 262144 + cbits c1 * 4096 + cbits c2 * 64 +
                        cbits c3), r3)
                    else ('�', r2)
                | [] => ('�', [])
              else ('�', r1)
          | [] => ('�', [])
        else ('�', rest)
    | [] => ('�', [])
  else ('�', rest)

/-- The Encoding Standard UTF-8 decoder without BOM handling. `fuel` bounds the
    number of code points; `utf8` supplies the input length, which suffices
    because every step consumes at least the lead byte. -/
def utf8Go : Nat → Bytes → List Char
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, b :: bs =>
      let (c, rest) := decodeOne b bs
      c :: utf8Go fuel rest

/-- Decode UTF-8 with replacement (Encoding Standard "UTF-8 decode without BOM"). -/
def utf8 (bytes : Bytes) : List Char := utf8Go bytes.length bytes

/-! ## Choosing the encoding (§3.2) -/

def isLabelSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\x0C' || c == '\r'

/-- Encoding Standard "get an encoding": trim ASCII whitespace, compare ASCII
    case-insensitively, and return the encoding name. -/
def getEncoding? (label : String) : Option String :=
  let trimmed := ((label.toList.dropWhile isLabelSpace).reverse.dropWhile isLabelSpace).reverse
  let key := String.ofList (trimmed.map Char.toLower)
  encodingLabels.lookup key

def charsetPrefix : Bytes := "@charset \"".toUTF8.toList

def labelByte (b : UInt8) : Bool := inRange 0x00 0x21 b || inRange 0x23 0x7F b

/-- The label of a §3.2 encoding declaration `@charset "XX*";` at the start of
    the first 1024 bytes. -/
def charsetLabel? (bytes : Bytes) : Option String :=
  let window := bytes.take 1024
  if charsetPrefix.isPrefixOf window then
    let afterPrefix := window.drop charsetPrefix.length
    let label := afterPrefix.takeWhile labelByte
    match afterPrefix.drop label.length with
    | 0x22 :: 0x3B :: _ => some (String.ofList (label.map fun b => Char.ofNat b.toNat))
    | _ => none
  else none

/-- The bytes to decode as UTF-8, or the reason they cannot be decoded. -/
def sniff (bytes : Bytes) : Except Unsupported Bytes :=
  match bytes with
  | 0xEF :: 0xBB :: 0xBF :: rest => .ok rest
  | 0xFE :: 0xFF :: _ | 0xFF :: 0xFE :: _ => .error .utf16Bom
  | _ =>
      match (charsetLabel? bytes).bind fun label => (getEncoding? label).map (label, ·) with
      | some (label, name) =>
          if name == "UTF-8" || name == "UTF-16BE" || name == "UTF-16LE" then .ok bytes
          else .error (.encoding label name)
      | none => .ok bytes

/-! ## Filtering code points (§3.3) -/

/-- Replace CR, FF and CR LF by LF, and NUL by U+FFFD. Lean characters are
    Unicode scalar values, so the surrogate case of §3.3 cannot arise. -/
def filter : List Char → List Char
  | [] => []
  | '\r' :: '\n' :: rest => '\n' :: filter rest
  | c :: rest =>
      if c == '\r' || c == '\x0C' then '\n' :: filter rest
      else if c == '\x00' then '�' :: filter rest
      else c :: filter rest

/-- The code points of a stylesheet given as bytes (§3.2, §3.3). -/
def stylesheet (bytes : Bytes) : Except Unsupported (List Char) :=
  (sniff bytes).map fun body => filter (utf8 body)

/-- The code points of a CSS string given as UTF-8 bytes: the input of the
    non-stylesheet entry points (§5.4). A UTF-8 BOM is removed ("UTF-8 decode"). -/
def string (bytes : Bytes) : List Char :=
  match bytes with
  | 0xEF :: 0xBB :: 0xBF :: rest => filter (utf8 rest)
  | _ => filter (utf8 bytes)

end Silmaril.Formats.Css.Decode
