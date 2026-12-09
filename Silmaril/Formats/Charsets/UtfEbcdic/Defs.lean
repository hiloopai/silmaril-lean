module

public import Silmaril.Formats.Charsets.UtfEbcdic.Mapping.Defs

/-!
# UTF-EBCDIC (Unicode Technical Report #16)

UTF-EBCDIC encodes every Unicode scalar value in two steps (UTR #16 version 8, §3):

1. **UTF-8-Mod** (§3.1, Table 1) turns the scalar value into an *I8-sequence*: `U+0000..U+009F`
   are one byte `00..9F` (the C0 controls, ASCII and the C1 controls); larger values take 2 to 5
   bytes, a lead byte `110yyyyy`, `1110zzzz`, `11110www` or `1111100r` followed by trailing bytes
   `101xxxxx` carrying five bits each (`i8Encode`). The bytes `00..9F` occur only as the
   one-byte sequences.
2. **Byte conversion** (§3.3, Tables 2 and 3) renames each I8 byte by a fixed permutation of
   `00..FF` (`Mapping.i8ToByte`, inverse `Mapping.byteToI8`), so that the 160 one-byte characters
   land where EBCDIC code pages put them.

The permutation is not a code page applied mechanically. On `00..9F` it agrees with
IBM-1047 (CCSID 1047) *except* that LF and NL are swapped: UTF-EBCDIC puts `U+000A` at `15` and
`U+0085` at `25`, against the CDRA pairing of every IBM page (`UtfEbcdic.Thms`). The 96 bytes
`A0..FF` of I8 are the leading and trailing bytes, allotted to the remaining EBCDIC bytes in
increasing order.

`decoder` is strict:

* it requires the shortest I8-sequence (UTR #16 §3.1 requires encoders to produce it and lets
  decoders skip the check; this decoder does not skip it, so decoding is unique);
* it rejects surrogate code points, values above `U+10FFFF` (lead bytes `FA..FF` after
  conversion), stray trailing bytes and truncated sequences.

The shadow flags of Table 4 (`Mapping.shadowFlags`) classify each UTF-EBCDIC byte; `shadowFlag`
computes the same classification from Table 3, and `UtfEbcdic.Thms` proves they agree.

Lemmas: `Silmaril.Formats.Charsets.UtfEbcdic.Thms`.
-/

@[expose] public section

namespace Silmaril.Formats.Charsets.UtfEbcdic

open Silmaril.Formats.Charsets

/-- The I8 byte of a UTF-EBCDIC byte (Table 3). -/
def toI8 (b : UInt8) : Nat := Mapping.byteToI8.getD b.toNat 0

/-- The UTF-EBCDIC byte of an I8 byte (Table 2). -/
def ofI8 (i : Nat) : UInt8 := (Mapping.i8ToByte.getD i 0).toUInt8

/-- UTF-8-Mod (Table 1): the I8-sequence of a scalar value, shortest form. -/
def i8Encode (c : Char) : List Nat :=
  let n := c.toNat
  let t (k : Nat) : Nat := 0xA0 ||| ((n >>> (5 * k)) &&& 0x1F)
  if n < 0xA0 then [n]
  else if n < 0x400 then [0xC0 ||| (n >>> 5), t 0]
  else if n < 0x4000 then [0xE0 ||| (n >>> 10), t 1, t 0]
  else if n < 0x40000 then [0xF0 ||| (n >>> 15), t 2, t 1, t 0]
  else [0xF8 ||| (n >>> 20), t 3, t 2, t 1, t 0]

/-- The UTF-EBCDIC bytes of one character. -/
def encodeChar (c : Char) : List UInt8 := (i8Encode c).map ofI8

/-- The UTF-EBCDIC encoding of a string. -/
def encode (s : String) : List UInt8 := s.toList.flatMap encodeChar

/-- An I8 lead byte: the number of trailing bytes and the payload bits; `none` for a trailing
byte `A0..BF` and for the leads `FC..FF` of 6- and 7-byte sequences, which only reach beyond
the Unicode code space. -/
def leadInfo (i : Nat) : Option (Nat × Nat) :=
  if i < 0xA0 then some (0, i)
  else if i < 0xC0 then none
  else if i < 0xE0 then some (1, i &&& 0x1F)
  else if i < 0xF0 then some (2, i &&& 0x0F)
  else if i < 0xF8 then some (3, i &&& 0x07)
  else if i < 0xFC then some (4, i &&& 0x03)
  else none

/-- The smallest scalar value that needs `k` trailing bytes (Table 1): a smaller value in a
longer sequence is not the shortest form. -/
def minValue : Nat → Nat
  | 0 => 0 | 1 => 0xA0 | 2 => 0x400 | 3 => 0x4000 | _ => 0x40000

/-- Read `k` trailing bytes (I8 `101xxxxx`), accumulating their five payload bits each. -/
def trails : Nat → Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, acc, bs => some (acc, bs)
  | _ + 1, _, [] => none
  | k + 1, acc, b :: bs =>
    if toI8 b &&& 0xE0 == 0xA0 then trails k (acc * 32 + (toI8 b &&& 0x1F)) bs else none

/-- Read one UTF-EBCDIC character. -/
def next : List UInt8 → Option (Char × List UInt8)
  | [] => none
  | b :: rest =>
    (leadInfo (toI8 b)).bind fun kv =>
      (trails kv.1 kv.2 rest).bind fun nr =>
        if minValue kv.1 ≤ nr.1 then (scalar? nr.1).map (·, nr.2) else none

/-- The Table 4 shadow flag computed from the I8 byte: `0` control, `1` graphic, `2..7` the
length of the sequence a lead byte starts, `9` a trailing byte. -/
def shadowFlag (i : Nat) : Nat :=
  if i < 0x20 ∨ (0x7F ≤ i ∧ i < 0xA0) then 0
  else if i < 0xA0 then 1
  else if i < 0xC0 then 9
  else if i < 0xE0 then 2
  else if i < 0xF0 then 3
  else if i < 0xF8 then 4
  else if i < 0xFC then 5
  else if i < 0xFE then 6
  else 7

theorem trails_length : ∀ {k acc bs n rest}, trails k acc bs = some (n, rest) →
    rest.length + k = bs.length
  | 0, _, _, _, _, h => by simp [trails] at h; simp [h.2]
  | _ + 1, _, [], _, _, h => by simp [trails] at h
  | k + 1, acc, b :: bs, n, rest, h => by
    simp only [trails] at h
    split at h
    · have := trails_length h; simp; omega
    · simp at h

theorem next_length {bs : List UInt8} {c : Char} {rest : List UInt8}
    (h : next bs = some (c, rest)) : rest.length < bs.length := by
  cases bs with
  | nil => exact nomatch h
  | cons b bs =>
    simp only [next, Option.bind_eq_some_iff] at h
    obtain ⟨kv, -, nr, hnr, h⟩ := h
    split at h
    · obtain ⟨_, -, he⟩ := Option.map_eq_some_iff.1 h
      cases he
      have := trails_length hnr
      simp only [List.length_cons]
      omega
    · simp at h

/-- The strict UTF-EBCDIC decoder. -/
def decoder : CodewordDecoder where
  name := "UTF-EBCDIC"
  next := next
  next_lt := next_length

/-- Decode a whole UTF-EBCDIC text. -/
def decode (bs : List UInt8) : Option String := decoder.decode bs

end Silmaril.Formats.Charsets.UtfEbcdic

end
