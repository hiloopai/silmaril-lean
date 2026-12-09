module

public import Silmaril.Formats.Bytes
public import Silmaril.Formats.Ascii.Checked.Thms
public import Silmaril.Formats.Utf8.Thms
public import Silmaril.Formats.Grammar.Alphabet.Prefix.Thms

/-!
# Cookbook Recipe 1: Bytes, Checked Slicing, UTF-8 vs. Scalar Units, and Checked ASCII

Standalone consumer examples using only public headers (`Silmaril.Formats.Bytes` and
`*.Thms`), with no hidden pre-opened namespaces.

Run:
```sh
lake build --wfail +Silmaril.Formats.Cookbook.BytesAscii
```
-/

namespace Silmaril.Formats.Cookbook.BytesAscii

open Silmaril.Formats (Bytes)
open Silmaril.Formats.Ascii.Checked (Char Text)
open Silmaril.Formats.Grammar.Alphabet (digit)
open Silmaril.Formats.Utf8 (encode IsWellFormed encode_eq_append)

/-! ## 1. Compact byte strings and checked half-open slicing -/

private def sampleBytes : Bytes := Bytes.ofList [0x63, 0x61, 0x66, 0xC3, 0xA9]

-- Positive: round-trip with `List UInt8` and exact half-open slice `[0, 3)` ("caf").
example : sampleBytes.toList = [0x63, 0x61, 0x66, 0xC3, 0xA9] ∧ sampleBytes.length = 5 := by
  decide +kernel

example : sampleBytes.slice? 0 (some 3) = some (Bytes.ofList [0x63, 0x61, 0x66]) := by
  decide +kernel

example : sampleBytes.slice? 3 none = some (Bytes.ofList [0xC3, 0xA9]) := by
  decide +kernel

-- Negative: out-of-range and reversed bounds return `none` instead of silently clamping.
example : sampleBytes.slice? 0 (some 6) = none ∧ sampleBytes.slice? 4 (some 2) = none := by
  decide +kernel

-- Head-length agreement cancels concatenation on `Formats.Bytes`.
example {h₁ t₁ h₂ t₂ : Bytes}
    (heq : h₁.append t₁ = h₂.append t₂) (hlen : h₁.length = h₂.length) :
    h₁ = h₂ ∧ t₁ = t₂ :=
  Bytes.append_inj heq hlen

/-! ## 2. UTF-8 byte count vs. Unicode scalar count -/

-- "café" has 4 Unicode scalars (`List Char`), but 5 UTF-8 bytes.
private def cafeChars : List _root_.Char := ['c', 'a', 'f', 'é']
private def cafeUtf8 : List UInt8 := encode cafeChars

example : cafeChars.length = 4 ∧ cafeUtf8.length = 5 := by decide +kernel

example : cafeUtf8 = sampleBytes.toList ∧
    String.fromUTF8? sampleBytes.data = some "café" := by decide +kernel

-- Negative: a byte slice `[0, 4)` inside valid UTF-8 splits the 2-byte scalar `é` (`C3 A9`)
-- and fails UTF-8 decoding.
example :
    (sampleBytes.slice? 0 (some 4)).bind (fun part => String.fromUTF8? part.data) = none := by
  decide +kernel

-- Splitting a UTF-8 encoding into two well-formed UTF-8 halves recovers a scalar split.
example {cs : List _root_.Char} {a b : List UInt8}
    (h : encode cs = a ++ b) (ha : IsWellFormed a) (hb : IsWellFormed b) :
    ∃ c₁ c₂, cs = c₁ ++ c₂ ∧ encode c₁ = a ∧ encode c₂ = b :=
  encode_eq_append h ha hb

/-! ## 3. Checked 7-bit ASCII: conversions, UTF-8 coherence, and meaningful failures -/

-- Positive: 7-bit ASCII (including NUL `0x00` and DEL `0x7F`) round-trips through bytes and UTF-8.
example : (Char.ofNat? 0x00).map Char.toByte = some 0x00 ∧
    (Char.ofNat? 0x41).map Char.toByte = some 0x41 ∧
    (Char.ofNat? 0x7F).map Char.toByte = some 0x7F := by decide +kernel

example : (Text.ofString? "caf").map Text.toBytes = some [0x63, 0x61, 0x66] ∧
    (Text.ofBytes? [0x00, 0x41, 0x7F]).map Text.toBytes = some [0x00, 0x41, 0x7F] := by
  decide +kernel

-- Any accepted checked ASCII `Text` has identical UTF-8 bytes and belongs to `Ascii.language`.
example {input : String} {t : Text} (h : Text.ofString? input = some t) :
    t.toString = input ∧
    input.toUTF8.data.toList = t.toBytes ∧
    t.toBytes ∈ Silmaril.Formats.Ascii.language := by
  have hval := Text.ofString?_eq_some_iff.mp h
  exact ⟨hval, hval ▸ t.utf8_toString, t.bytes_mem_language⟩

-- Negative (meaningful failures):
-- 1. Valid multi-byte UTF-8 (`"é"` / `[0xC3, 0xA9]`) is rejected by checked ASCII.
-- 2. Bytes `>= 0x80` and code points `>= 128` are rejected instead of truncated.
-- 3. `'Ł'` (`U+0141`, whose low 8 bits equal `'A'` = `0x41`) is rejected rather than colliding.
example :
    Text.ofString? "café" = none ∧
    Text.ofBytes? [0xC3, 0xA9] = none ∧
    Char.ofByte? 0x80 = none ∧
    Char.ofNat? 128 = none ∧
    Char.ofChar? 'Ł' = none ∧
    UInt8.ofNat ('Ł' : _root_.Char).toNat = UInt8.ofNat ('A' : _root_.Char).toNat := by
  decide +kernel

/-! ## 4. Checked ASCII classes in byte-prefix parsers and scalar regexes -/

-- Positive: `digit` consumes a maximal ASCII digit run and stops at non-ASCII bytes.
example : digit.oneOrMoreBytes [0x34, 0x32, 0xC3, 0xA9] =
    some ([0x34, 0x32], [0xC3, 0xA9]) := by decide +kernel

-- Negative: non-ASCII fullwidth digit `'９'` and high byte `0x80` are rejected.
example : digit.byteParser [0x80] = none ∧
    Silmaril.Accept.Regex.Expr.matchB Empty.elim digit.scalarRegex ['９'] = false := by
  decide +kernel

end Silmaril.Formats.Cookbook.BytesAscii
