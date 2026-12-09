module

import Silmaril.Formats.Charsets.UtfEbcdic.Thms
meta import Silmaril.Formats.Charsets.UtfEbcdic.Defs
meta import Silmaril.Formats.Charsets.Ebcdic.Defs

/-! Executable checks for UTF-EBCDIC: encodings at every length boundary of Table 1, the round
trip for every scalar value, unique decoding of every one- and two-byte input, and strict
rejection. -/

open Silmaril.Formats.Charsets Silmaril.Formats.Charsets.UtfEbcdic

/-! ## UTF-8-Mod (I8) at the boundaries of Table 1 -/

#guard i8Encode (Char.ofNat 0x9F) = [0x9F]
#guard i8Encode (Char.ofNat 0xA0) = [0xC5, 0xA0]
#guard i8Encode (Char.ofNat 0x3FF) = [0xDF, 0xBF]
#guard i8Encode (Char.ofNat 0x400) = [0xE1, 0xA0, 0xA0]
#guard i8Encode (Char.ofNat 0x3FFF) = [0xEF, 0xBF, 0xBF]
#guard i8Encode (Char.ofNat 0x4000) = [0xF0, 0xB0, 0xA0, 0xA0]
#guard i8Encode (Char.ofNat 0x3FFFF) = [0xF7, 0xBF, 0xBF, 0xBF]
#guard i8Encode (Char.ofNat 0x40000) = [0xF8, 0xA8, 0xA0, 0xA0, 0xA0]
#guard i8Encode (Char.ofNat 0x10FFFF) = [0xF9, 0xA1, 0xBF, 0xBF, 0xBF]

/-! ## UTF-EBCDIC bytes -/

#guard encode "A" = [0xC1]
#guard encode "a0 " = [0x81, 0xF0, 0x40]
#guard encode "\x00" = [0x00]
#guard encode "\n" = [0x15]
#guard encode "\x85" = [0x25]
#guard encode "[]^" = [0xAD, 0xBD, 0x5F]
#guard encode "é" = [0x8B, 0x4A]
#guard (encode "€").length = 3
#guard (encode "😀").length = 4
#guard (encode (String.singleton (Char.ofNat 0x10FFFF))).length = 5
-- Single-byte characters agree with IBM-1047 except LF and NEL …
#guard Ebcdic.decode .ibm1047 (encode "Hello, [World]^") = some "Hello, [World]^"
#guard Ebcdic.decode .ibm1047 (encode "\n") = some "\x85"
-- … and not with IBM037, whose brackets and circumflex sit elsewhere.
#guard Ebcdic.decode .ibm037 (encode "[]^") = some "Ý¨¬"

/-! ## Round trip and uniqueness, exhaustively -/

-- Every scalar value `U+0000..U+10FFFF` (surrogates excluded) decodes back from its encoding.
#guard (List.range 0x110000).all fun n =>
  match scalar? n with
  | some c => decode (encodeChar c) == some (String.singleton c)
  | none => true

-- Every one- and two-byte input that decodes is the encoding of what it decodes to.
#guard (List.range 65792).all fun i =>
  let w := if i < 256 then [i.toUInt8] else [((i - 256) / 256).toUInt8, ((i - 256) % 256).toUInt8]
  match decode w with
  | some s => encode s == w
  | none => true

/-! ## Strict rejection -/

private meta def ofI8s (is : List Nat) : List UInt8 := is.map ofI8

-- A stray trailing byte, and truncated sequences.
#guard decode (ofI8s [0xA0]) = none
#guard decode (ofI8s [0xC5]) = none
#guard decode (ofI8s [0xF9, 0xA1, 0xBF, 0xBF]) = none
-- A lead followed by a non-trailing byte.
#guard decode (ofI8s [0xC5, 0x41]) = none
-- Non-shortest forms: `U+0041` in two bytes, `U+00A0` in three.
#guard decode (ofI8s [0xC2, 0xA1]) = none
#guard decode (ofI8s [0xE0, 0xA5, 0xA0]) = none
-- A surrogate code point (`U+D800`) and values past `U+10FFFF`.
#guard decode (ofI8s [0xF1, 0xB6, 0xA0, 0xA0]) = none
#guard decode (ofI8s [0xF9, 0xA2, 0xA0, 0xA0, 0xA0]) = none
#guard decode (ofI8s [0xFA, 0xA0, 0xA0, 0xA0, 0xA0]) = none
-- Leads of 6- and 7-byte sequences (UCS-4 beyond Unicode).
#guard decode (ofI8s [0xFC, 0xA0, 0xA0, 0xA0, 0xA0, 0xA0]) = none
#guard decode (ofI8s [0xFE, 0xA0, 0xA0, 0xA0, 0xA0, 0xA0, 0xA0]) = none
