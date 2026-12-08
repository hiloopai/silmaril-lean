module

public import Silmaril.Formats.Unicode.UTF8.Thms
public import Silmaril.Formats.Unicode.UTF16.Thms
public import Silmaril.Formats.Unicode.UTF32.Thms
public import Silmaril.Formats.Unicode.WTF8.Thms
public import Silmaril.Formats.Unicode.Compact.Thms
public import Silmaril.Formats.Unicode.Punycode.Thms
public import Silmaril.Formats.Unicode.TextDecoder.Thms

/-!
# Unicode encodings: pinned test vectors

Every vector is checked by the kernel (`decide +kernel`). Sources (pinned in
`docs/formats/unicode-encodings.md`):

* Unicode 16.0.0, Chapter 3: Table 3-4 ("Examples of Unicode Encoding Forms": `U+004D`,
  `U+0430`, `U+4E8C`, `U+10302` in UTF-32, UTF-16 and UTF-8), the encoding-scheme
  serializations of the same text in D98 (UTF-16) and D101 (UTF-32), Table 3-7 rows and the
  surrogate and codespace boundaries of §3.8–§3.9;
* RFC 3629 §7 (UTF-8 examples, including a text with a byte-order mark);
* the WTF-8 specification (§4.2 pairing, §6 the forbidden surrogate pair byte sequence, §6.4
  projections, §6.5 concatenation);
* the Component Model Canonical ABI at `a25fc0b` (`latin1+utf16` choice and `utf16_tag`);
* RFC 3492 §7.1 is already checked in `Silmaril.Encoding.Punycode`; here one round trip through
  the adapter.
-/

@[expose] public section

namespace Silmaril.Formats.Unicode.Tests

open Silmaril.Formats.Unicode

/-- A code-point literal. -/
def cp (n : Nat) (h : n < 0x110000 := by decide) : CodePoint := ⟨n, h⟩

/-- A scalar-value literal by number (for invisible or reserved characters). -/
def ch (n : Nat) : Char := Char.ofNat n

/-! ## Table 3-4: one scalar value in each encoding form -/

-- `U+004D`, `U+0430`, `U+4E8C`, `U+10302` in UTF-8.
example : UTF8.encodeChars ['M', ch 0x0430, ch 0x4E8C, ch 0x10302] =
    [0x4D, 0xD0, 0xB0, 0xE4, 0xBA, 0x8C, 0xF0, 0x90, 0x8C, 0x82] := by decide +kernel
-- … in UTF-16.
example : UTF16.encodeChars ['M', ch 0x0430, ch 0x4E8C, ch 0x10302] =
    [0x004D, 0x0430, 0x4E8C, 0xD800, 0xDF02] := by decide +kernel
-- … in UTF-32.
example : UTF32.encodeChars ['M', ch 0x0430, ch 0x4E8C, ch 0x10302] =
    [0x0000004D, 0x00000430, 0x00004E8C, 0x00010302] := by decide +kernel
-- And back.
example : UTF8.decodeStrict [0x4D, 0xD0, 0xB0, 0xE4, 0xBA, 0x8C, 0xF0, 0x90, 0x8C, 0x82] =
    some ['M', ch 0x0430, ch 0x4E8C, ch 0x10302] := by decide +kernel
example : UTF16.decode? [0x004D, 0x0430, 0x4E8C, 0xD800, 0xDF02] =
    some ['M', ch 0x0430, ch 0x4E8C, ch 0x10302] := by decide +kernel
example : UTF32.decode? [0x0000004D, 0x00000430, 0x00004E8C, 0x00010302] =
    some ['M', ch 0x0430, ch 0x4E8C, ch 0x10302] := by decide +kernel

/-! ## UTF-8: RFC 3629 §7 and the width boundaries of Table 3-6 -/

-- "A≢Α." and "한국어".
example : UTF8.encodeChars ['A', '≢', 'Α', '.'] = [0x41, 0xE2, 0x89, 0xA2, 0xCE, 0x91, 0x2E] := by
  decide +kernel
example : UTF8.encodeChars ['한', '국', '어'] =
    [0xED, 0x95, 0x9C, 0xEA, 0xB5, 0xAD, 0xEC, 0x96, 0xB4] := by decide +kernel
-- `U+FEFF U+233B4`: in UTF-8 the mark is the character `U+FEFF` (three bytes), not stripped.
example : UTF8.decodeStrict [0xEF, 0xBB, 0xBF, 0xF0, 0xA3, 0x8E, 0xB4] =
    some [ch 0xFEFF, '𣎴'] := by decide +kernel

-- Widths at every boundary: `7F|80`, `7FF|800`, `FFFF|10000`, and the last code point.
example : (UTF8.encodeNat 0x7F, UTF8.encodeNat 0x80) = ([0x7F], [0xC2, 0x80]) := by decide +kernel
example : (UTF8.encodeNat 0x7FF, UTF8.encodeNat 0x800) =
    ([0xDF, 0xBF], [0xE0, 0xA0, 0x80]) := by decide +kernel
example : (UTF8.encodeNat 0xFFFF, UTF8.encodeNat 0x10000) =
    ([0xEF, 0xBF, 0xBF], [0xF0, 0x90, 0x80, 0x80]) := by decide +kernel
example : UTF8.encodeNat 0x10FFFF = [0xF4, 0x8F, 0xBF, 0xBF] := by decide +kernel
example : (UTF8.width 0x7F, UTF8.width 0x80, UTF8.width 0x7FF, UTF8.width 0x800,
    UTF8.width 0xFFFF, UTF8.width 0x10000) = (1, 2, 2, 3, 3, 4) := by decide +kernel

-- The single-codeword stream decoder returns the rest of the stream.
example : UTF8.decodeOne [0xE2, 0x82, 0xAC, 0x41] = some (cp 0x20AC, [0x41]) := by decide +kernel
example : UTF8.decodeOneStrict [0xF4, 0x8F, 0xBF, 0xBF] = some (ch 0x10FFFF, []) := by
  decide +kernel

-- Surrogates: generalized UTF-8 spells them `ED A0..BF 80..BF`; strict UTF-8 rejects them.
example : (UTF8.encodeCP (cp 0xD800), UTF8.encodeCP (cp 0xDFFF)) =
    ([0xED, 0xA0, 0x80], [0xED, 0xBF, 0xBF]) := by decide +kernel
example : UTF8.decode [0xED, 0xA0, 0x80] = some [cp 0xD800] := by decide +kernel
example : UTF8.decodeStrict [0xED, 0xA0, 0x80] = none := by decide +kernel
example : UTF8.decodeOneStrict [0xED, 0xBF, 0xBF] = none := by decide +kernel
-- The scalar values next to them are fine.
example : UTF8.decodeStrict [0xED, 0x9F, 0xBF, 0xEE, 0x80, 0x80] = some [ch 0xD7FF, ch 0xE000] := by
  decide +kernel

-- Rejected even by generalized UTF-8: overlongs, values above `10FFFF`, `F5..FF`, stray and
-- missing continuation bytes.
example : UTF8.decode [0xC0, 0x80] = none := by decide +kernel
example : UTF8.decode [0xC1, 0xBF] = none := by decide +kernel
example : UTF8.decode [0xE0, 0x9F, 0xBF] = none := by decide +kernel
example : UTF8.decode [0xF0, 0x8F, 0xBF, 0xBF] = none := by decide +kernel
example : UTF8.decode [0xF4, 0x90, 0x80, 0x80] = none := by decide +kernel
example : UTF8.decode [0xF5, 0x80, 0x80, 0x80] = none := by decide +kernel
example : UTF8.decode [0x80] = none := by decide +kernel
example : UTF8.decode [0xE2, 0x82] = none := by decide +kernel
example : UTF8.decode [0xC3, 0x41] = none := by decide +kernel

/-! ## UTF-16, WTF-16 and the byte-order mark -/

-- Every code-unit list has code points, lone surrogates included, and survives the trip.
example : UTF16.toCodePoints [0xD83D, 0xDE00] = [cp 0x1F600] := by decide +kernel
example : UTF16.toCodePoints [0xD800, 0x0041] = [cp 0xD800, cp 0x41] := by decide +kernel
example : UTF16.toCodePoints [0xDC00, 0xD800] = [cp 0xDC00, cp 0xD800] := by decide +kernel
example : UTF16.encode (UTF16.toCodePoints [0xDC00, 0xD800, 0xDBFF]) = [0xDC00, 0xD800, 0xDBFF] :=
    by
  decide +kernel
-- … but only the scalar strings are strict UTF-16.
example : UTF16.decode? [0xD800, 0x0041] = none := by decide +kernel
example : UTF16.decode? [0xDC00] = none := by decide +kernel
example : UTF16.decodeOne [0xD83D, 0xDE00, 0x0041] = some ('😀', [0x0041]) := by decide +kernel
example : UTF16.decodeOne [0xD83D, 0x0041] = none := by decide +kernel
-- `encode` is not injective off the pair-free code-point lists: a surrogate pair written as two
-- code points gives the same units as the supplementary code point.
example : UTF16.encode [cp 0xD800, cp 0xDC00] = UTF16.encode [cp 0x10000] := by decide +kernel
example : ¬ PairFree [cp 0xD800, cp 0xDC00] := by decide +kernel

-- UTF-16BE / UTF-16LE: an initial `FE FF` / `FF FE` is the character `U+FEFF`, kept.
example : UTF16.decodeBytes .big [0xFE, 0xFF, 0x00, 0x41] = some [ch 0xFEFF, 'A'] := by
  decide +kernel
example : UTF16.decodeBytes .little [0xFF, 0xFE, 0x41, 0x00] = some [ch 0xFEFF, 'A'] := by
  decide +kernel
example : UTF16.decodeBytes .big [0x00, 0x41, 0x00] = none := by decide +kernel
-- The UTF-16 scheme: the mark selects the byte order and is removed; none means big-endian.
example : UTF16.decodeScheme [0xFE, 0xFF, 0x00, 0x41] = some ['A'] := by decide +kernel
example : UTF16.decodeScheme [0xFF, 0xFE, 0x41, 0x00] = some ['A'] := by decide +kernel
example : UTF16.decodeScheme [0x00, 0x41] = some ['A'] := by decide +kernel
example : UTF16.encodeSchemeBOM .little ['😀'] = [0xFF, 0xFE, 0x3D, 0xD8, 0x00, 0xDE] := by
  decide +kernel
-- Why `decodeScheme_encodeBytes_big` needs its hypothesis: unmarked big-endian text starting
-- with `U+FEFF` loses it, and text starting with `U+FFFE` is read as little-endian.
example : UTF16.decodeScheme (UTF16.encodeBytes .big [ch 0xFEFF, 'A']) = some ['A'] := by
  decide +kernel
example : UTF16.decodeScheme (UTF16.encodeBytes .big [ch 0xFFFE, 'A']) = some [ch 0x4100] := by
  decide +kernel

-- D98: the three UTF-16 encoding-scheme serializations of `<004D 0430 4E8C D800 DF02>`.
example : UTF16.decodeScheme [0xFE, 0xFF, 0x00, 0x4D, 0x04, 0x30, 0x4E, 0x8C, 0xD8, 0x00, 0xDF, 0x02] =
    some ['M', ch 0x0430, ch 0x4E8C, ch 0x10302] := by decide +kernel
example : UTF16.decodeScheme [0xFF, 0xFE, 0x4D, 0x00, 0x30, 0x04, 0x8C, 0x4E, 0x00, 0xD8, 0x02, 0xDF] =
    some ['M', ch 0x0430, ch 0x4E8C, ch 0x10302] := by decide +kernel
example : UTF16.decodeScheme [0x00, 0x4D, 0x04, 0x30, 0x4E, 0x8C, 0xD8, 0x00, 0xDF, 0x02] =
    some ['M', ch 0x0430, ch 0x4E8C, ch 0x10302] := by decide +kernel

/-! ## UTF-32 -/

-- D101: the three UTF-32 encoding-scheme serializations of `<0000004D 00000430 00004E8C 00010302>`.
example : UTF32.decodeScheme [0x00, 0x00, 0xFE, 0xFF, 0x00, 0x00, 0x00, 0x4D, 0x00, 0x00, 0x04, 0x30,
    0x00, 0x00, 0x4E, 0x8C, 0x00, 0x01, 0x03, 0x02] =
    some ['M', ch 0x0430, ch 0x4E8C, ch 0x10302] := by decide +kernel
example : UTF32.decodeScheme [0xFF, 0xFE, 0x00, 0x00, 0x4D, 0x00, 0x00, 0x00, 0x30, 0x04, 0x00, 0x00,
    0x8C, 0x4E, 0x00, 0x00, 0x02, 0x03, 0x01, 0x00] =
    some ['M', ch 0x0430, ch 0x4E8C, ch 0x10302] := by decide +kernel
example : UTF32.decodeScheme [0x00, 0x00, 0x00, 0x4D, 0x00, 0x00, 0x04, 0x30, 0x00, 0x00, 0x4E, 0x8C,
    0x00, 0x01, 0x03, 0x02] =
    some ['M', ch 0x0430, ch 0x4E8C, ch 0x10302] := by decide +kernel

example : UTF32.encodeBytes .big ['𐌂'] = [0x00, 0x01, 0x03, 0x02] := by decide +kernel
example : UTF32.encodeBytes .little ['𐌂'] = [0x02, 0x03, 0x01, 0x00] := by decide +kernel
-- Surrogate code units and values above `10FFFF` are ill-formed; so is a partial unit.
example : UTF32.decodeBytes .big [0x00, 0x00, 0xD8, 0x00] = none := by decide +kernel
example : UTF32.decodeBytes .big [0x00, 0x11, 0x00, 0x00] = none := by decide +kernel
example : UTF32.decodeBytes .big [0x00, 0x10, 0xFF, 0xFF] = some [ch 0x10FFFF] := by decide +kernel
example : UTF32.decodeBytes .big [0x00, 0x00, 0x00] = none := by decide +kernel
-- The UTF-32 scheme.
example : UTF32.decodeScheme [0x00, 0x00, 0xFE, 0xFF, 0x00, 0x00, 0x00, 0x41] = some ['A'] := by
  decide +kernel
example : UTF32.decodeScheme [0xFF, 0xFE, 0x00, 0x00, 0x41, 0x00, 0x00, 0x00] = some ['A'] := by
  decide +kernel
example : UTF32.decodeScheme (UTF32.encodeBytes .big [ch 0xFEFF, 'A']) = some ['A'] := by
  decide +kernel
-- Unlike UTF-16, a leading `U+FFFE` survives (big-endian `00 00 FF FE` is not a mark).
example : UTF32.decodeScheme (UTF32.encodeBytes .big [ch 0xFFFE, 'A']) = some [ch 0xFFFE, 'A'] := by
  decide +kernel

/-! ## WTF-8 -/

-- WTF-16 → WTF-8: a pair becomes one four-byte code point; lone and reversed surrogates stay.
example : WTF8.ofWTF16 [0xD83D, 0xDCA9] = [0xF0, 0x9F, 0x92, 0xA9] := by decide +kernel
example : WTF8.ofWTF16 [0xD83D] = [0xED, 0xA0, 0xBD] := by decide +kernel
example : WTF8.ofWTF16 [0xDCA9, 0xD83D] = [0xED, 0xB2, 0xA9, 0xED, 0xA0, 0xBD] := by decide +kernel
example : WTF8.toWTF16? [0xED, 0xB2, 0xA9, 0xED, 0xA0, 0xBD] = some [0xDCA9, 0xD83D] := by
  decide +kernel
-- The encoded pair `ED A0 BD ED B2 A9` (CESU-8 style) is generalized UTF-8 but not WTF-8.
example : UTF8.decode [0xED, 0xA0, 0xBD, 0xED, 0xB2, 0xA9] = some [cp 0xD83D, cp 0xDCA9] := by
  decide +kernel
example : WTF8.isWellFormed [0xED, 0xA0, 0xBD, 0xED, 0xB2, 0xA9] = false := by decide +kernel
-- So byte concatenation leaves WTF-8; `concat` joins the pair.
example : WTF8.isWellFormed ([0xED, 0xA0, 0xBD] ++ [0xED, 0xB2, 0xA9]) = false := by decide +kernel
example : WTF8.concat [0xED, 0xA0, 0xBD] [0xED, 0xB2, 0xA9] = some [0xF0, 0x9F, 0x92, 0xA9] := by
  decide +kernel
example : WTF8.concat [0xED, 0xB2, 0xA9] [0xED, 0xA0, 0xBD] =
    some [0xED, 0xB2, 0xA9, 0xED, 0xA0, 0xBD] := by decide +kernel
-- The scalar projections: exact (fails on a surrogate) and lossy (`U+FFFD`).
example : WTF8.toScalars? [0x41, 0xED, 0xA0, 0xBD] = none := by decide +kernel
example : WTF8.toScalarsLossy [0x41, 0xED, 0xA0, 0xBD] = some ['A', '�'] := by decide +kernel
example : WTF8.toScalars? [0x41, 0xF0, 0x9F, 0x92, 0xA9] = some ['A', '💩'] := by decide +kernel

/-! ## Compact strings (`latin1+utf16`) -/

-- The canonical choice: Latin-1 when every character is below `U+0100`.
example : CompactString.encode ['c', 'a', 'f', 'é'] = .latin1 [0x63, 0x61, 0x66, 0xE9] := by
  decide +kernel
example : CompactString.encode ['1', '€'] = .utf16 [0x0031, 0x20AC] := by decide +kernel
-- A non-canonical UTF-16 payload of Latin-1 text decodes too.
example : CompactString.decode? (.utf16 [0x0041]) = some ['A'] := by decide +kernel
example : CompactString.encode ['A'] ≠ .utf16 [0x0041] := by decide +kernel
-- The UTF-16 payload is strict: a lone surrogate fails (the Canonical ABI traps).
example : CompactString.decode? (.utf16 [0xD800]) = none := by decide +kernel
-- The tag (`utf16_tag` for 32-bit memories, `1 << 31`) and the payload length.
example : CompactString.taggedLength 31 (.utf16 [0x0031, 0x20AC]) = 2 ^ 31 + 2 := by decide +kernel
example : CompactString.payloadLength 31 (2 ^ 31 + 2) = 4 := by decide +kernel
example : CompactString.payloadLength 31 2 = 2 := by decide +kernel
example : CompactString.ofPayload? 31 (2 ^ 31 + 1) [0xAC, 0x20] = some (.utf16 [0x20AC]) := by
  decide +kernel

/-! ## Punycode -/

-- RFC 3492 is a whole-string code: `bücher` is `bcher-kva`.
example : Punycode.encodeChars ['b', 'ü', 'c', 'h', 'e', 'r'] =
    ['b', 'c', 'h', 'e', 'r', '-', 'k', 'v', 'a'] := by
  decide +kernel
example : Punycode.decodeChars? ['b', 'c', 'h', 'e', 'r', '-', 'k', 'v', 'a'] =
    some ['b', 'ü', 'c', 'h', 'e', 'r'] := by decide +kernel

/-! ### As `Formats.TextDecoder` decoders -/

section Decoders
open Silmaril.Formats.Unicode.Decoders

/-- D98: under the UTF-16 scheme `FF FE` is a mark and is removed; under UTF-16LE (and the
foundation's `utf16Dec false`) it is the text `U+FEFF`. -/
example : (utf16SchemeDec [0xFF, 0xFE, 0x41, 0x00]).map String.toList = some ['A'] := by
  decide +kernel
example : (utf16BytesDec .little [0xFF, 0xFE, 0x41, 0x00]).map String.toList =
    some [ch 0xFEFF, 'A'] := by decide +kernel
/-- D101: a big-endian UTF-32 mark. -/
example : (utf32SchemeDec [0x00, 0x00, 0xFE, 0xFF, 0x00, 0x00, 0x00, 0x41]).map String.toList =
    some ['A'] := by decide +kernel
/-- An encoded lone surrogate: rejected by strict UTF-8, `U+FFFD` under lossy WTF-8. -/
example : utf8StrictDec [0xED, 0xA0, 0x80] = none := by decide +kernel
example : (wtf8LossyDec [0xED, 0xA0, 0x80]).map String.toList = some [ch 0xFFFD] := by
  decide +kernel
/-- Codeword decoders: exactly one codeword (Table 3-4, `U+10302`). -/
example : utf8Codeword [0xF0, 0x90, 0x8C, 0x82] = some (ch 0x10302) := by decide +kernel
example : utf8Codeword [0xF0, 0x90, 0x8C, 0x82, 0x41] = none := by decide +kernel
example : utf16Codeword [0xD800, 0xDF02] = some (ch 0x10302) := by decide +kernel
example : utf16Codeword [0xD800] = none := by decide +kernel
example : utf32UnitDec.dec (0xD800 : UInt32) = none := by decide +kernel

/-- Renamings through `natChar`: a surrogate codeword renames to its (rejected) number, a
non-codeword to `rejectedCode`, and a surrogate number to an encoded surrogate. -/
example : @Eq (Nat) (utf8CodewordToNat.ren ([0xED, 0xA0, 0x80] : List UInt8)) 0xD800 := rfl
example : @Eq (Nat) (utf8CodewordToNat.ren ([0x41, 0x42] : List UInt8)) rejectedCode := rfl
example : @Eq (List UInt8) (natToUtf8Codeword.ren (0xD800 : Nat)) [0xED, 0xA0, 0x80] := rfl
example : @Eq (List UInt8) (natToUtf8Codeword.ren (0x110000 : Nat)) [0xFF] := rfl
example : @Eq (List UInt16) (natToUtf16Codeword.ren (0x10302 : Nat)) [0xD800, 0xDF02] := rfl
example : @Eq (Nat) (utf16CodewordToNat.ren ([0xD800, 0xDF02] : List UInt16)) 0x10302 := rfl
example : @Eq (Nat) (utf16CodewordToNat.ren ([0xDF02, 0xD800] : List UInt16)) rejectedCode := rfl
/-- Byte order is part of the codeword decoder; a codeword decoder never strips `U+FEFF`. -/
example : utf16ByteCodeword .big [0x00, 0x41] = some 'A' := by decide +kernel
example : utf16ByteCodeword .little [0x00, 0x41] = some (ch 0x4100) := by decide +kernel
example : utf16ByteCodeword .big [0xFE, 0xFF] = some (ch 0xFEFF) := by decide +kernel
example : utf16ByteCodeword .little [0x00, 0xD8, 0x02, 0xDF] = some (ch 0x10302) := by
  decide +kernel
example : utf32ByteCodeword .little [0x41, 0x00, 0x00, 0x00] = some 'A' := by decide +kernel
example : utf32ByteCodeword .big [0x41, 0x00, 0x00, 0x00] = none := by decide +kernel
/-- WTF-8 and WTF-16 decode to code points, lone surrogates included; an encoded surrogate
pair is not WTF-8. -/
example : wtf8Dec.dec ([0xED, 0xA0, 0x80] : List UInt8) = some [cp 0xD800] := by decide +kernel
example : wtf8Dec.dec ([0xED, 0xA0, 0xBD, 0xED, 0xB2, 0xA9] : List UInt8) = none := by
  decide +kernel
example : wtf16Dec.dec ([0xD83D, 0xDCA9, 0xD800] : List UInt16) = some [cp 0x1F4A9, cp 0xD800] := by
  decide +kernel
example : @Eq (List UInt8) (wtf16ToWtf8.ren ([0xD83D, 0xDCA9] : List UInt16))
    [0xF0, 0x9F, 0x92, 0xA9] := rfl
/-- Punycode decoding does not respect `++`: `a-` is `a`, but `a-a-` is `a-a`, not `aa`. -/
example : (punycodeTextDec.dec (['a', '-'] : List Char)).map String.toList = some ['a'] := by
  decide +kernel
example : (punycodeTextDec.dec ((['a', '-'] ++ ['a', '-'] : List Char))).map String.toList =
    some ['a', '-', 'a'] := by decide +kernel

/-- Canonical-domain isomorphisms compute: the UTF-8 codeword `C3 A9` is the scalar `E9`, and
back; the scalar `10302` is the UTF-16 pair `D800 DF02`. -/
example : @Eq Nat (utf8ScalarIso.hom.hom.ren ⟨([0xC3, 0xA9] : List UInt8), by decide +kernel⟩).1
    0xE9 := rfl
example : (utf8ScalarIso.inv.hom.ren ⟨(0xE9 : Nat), by decide +kernel⟩).1 = [0xC3, 0xA9] := rfl
example : (utf16ScalarIso.inv.hom.ren ⟨(0x10302 : Nat), by decide +kernel⟩).1 =
    [0xD800, 0xDF02] := rfl
example : @Eq Nat (utf32ScalarIso.hom.hom.ren ⟨(0x1F4A9 : UInt32), by decide +kernel⟩).1
    0x1F4A9 := rfl

end Decoders

end Silmaril.Formats.Unicode.Tests

end
