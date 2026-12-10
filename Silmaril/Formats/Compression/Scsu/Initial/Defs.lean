module

/-! # SCSU (UTS #6), single-byte mode in the initial state

A bounded slice of the Standard Compression Scheme for Unicode, from
Unicode Technical Standard #6, *A Standard Compression Scheme for Unicode*,
version 3.6 (revision 4, 2005-05-06),
<https://www.unicode.org/reports/tr6/tr6-4.html>. See
`docs/projects/formats/scsu.md` for the pinned document hash and the clauses used.

**Scope.** Decoding starts in the initial state (§7.1): single-byte mode, with
dynamically positioned window 0 active and every window at its default
position (Table 5). This slice admits only byte streams that never change that
state:

- *pass* bytes `00`, `09`, `0A`, `0D`, `20`–`7F` denote `U+00XX` (Table 6);
- bytes `80`–`FF` denote `DynamicOffset[0] + (xx - 80) = U+00XX` in the
  active window 0 (§6.1.1);
- `SQn byte` (tags `01`–`08`) quotes one character: static window `n` for
  `byte < 80` (§6.2.1, Table 4), and the default dynamic window `n` otherwise
  (§6.2);
- `SQU hbyte lbyte` (tag `0E`) quotes one UTF-16 code unit
  `(hbyte << 8) + lbyte` (Table 1). A supplementary character is two quoted
  surrogates (§7.3).

The locking shifts `SCn` and `SCU`, the window definitions `SDn` and `SDX`,
and the reserved tag `0C` are outside this slice. While none of them occurs,
the decoder state is the initial one throughout, so `Wire` is exactly UTS #6
decoding restricted to these streams. Following UTS #6 §6.2.2, `SQ0` with a
byte in `20`–`7F` is admitted on decoding but never produced by the encoder.

`Wire stored units` relates stored bytes to UTF-16 code units, as naturals.
`Decodes stored s` says they are the code units of the string `s`. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Scsu.Initial

/-- Static window starting offsets, windows 0–7 (UTS #6 Table 4). -/
def staticOffset (n : Nat) : Nat :=
  [0x0000, 0x0080, 0x0100, 0x0300, 0x2000, 0x2080, 0x2100, 0x3000].getD n 0

/-- Default dynamic window starting offsets, windows 0–7 (UTS #6 Table 5). -/
def dynamicOffset (n : Nat) : Nat :=
  [0x0080, 0x00C0, 0x0400, 0x0600, 0x0900, 0x3040, 0x30A0, 0xFF00].getD n 0

/-- Pass bytes: `00`, `09`, `0A`, `0D`, `20`–`7F` (UTS #6 Table 6). -/
def IsPass (b : Nat) : Prop := b = 0x00 ∨ b = 0x09 ∨ b = 0x0A ∨ b = 0x0D ∨ (0x20 ≤ b ∧ b ≤ 0x7F)

instance (b : Nat) : Decidable (IsPass b) := by unfold IsPass; infer_instance

/-- The code unit quoted by `SQn byte`. -/
def quoted (n b : Nat) : Nat := if b < 0x80 then staticOffset n + b else dynamicOffset n + (b - 0x80)

/-- The tag `SQU` (UTS #6 Table 6). -/
def squ : UInt8 := 0x0E

/-- Stored bytes denote a sequence of UTF-16 code units, in this slice. -/
inductive Wire : List UInt8 → List Nat → Prop
  | nil : Wire [] []
  | pass {b : UInt8} {rest : List UInt8} {units : List Nat} (h : IsPass b.toNat) :
      Wire rest units → Wire (b :: rest) (b.toNat :: units)
  | window {b : UInt8} {rest : List UInt8} {units : List Nat} (h : 0x80 ≤ b.toNat) :
      Wire rest units → Wire (b :: rest) ((dynamicOffset 0 + (b.toNat - 0x80)) :: units)
  | quote {t b : UInt8} {rest : List UInt8} {units : List Nat} (h : 0x01 ≤ t.toNat ∧ t.toNat ≤ 0x08) :
      Wire rest units → Wire (t :: b :: rest) (quoted (t.toNat - 1) b.toNat :: units)
  | quoteUnicode {hb lb : UInt8} {rest : List UInt8} {units : List Nat} :
      Wire rest units → Wire (squ :: hb :: lb :: rest) ((hb.toNat * 0x100 + lb.toNat) :: units)

/-- UTF-16 code units of one scalar value. -/
def charUnits (c : Char) : List Nat :=
  if c.toNat < 0x10000 then [c.toNat]
  else [0xD800 + (c.toNat - 0x10000) / 0x400, 0xDC00 + (c.toNat - 0x10000) % 0x400]

/-- UTF-16 code units of a string. -/
def utf16 (s : String) : List Nat := s.toList.flatMap charUnits

/-- The stored bytes are an SCSU encoding of `s`, in this slice. -/
def Decodes (stored : List UInt8) (s : String) : Prop := Wire stored (utf16 s)

/-- A computable decoder for the slice; `none` outside it. -/
def decodeUnits : List UInt8 → Option (List Nat)
  | [] => some []
  | b :: rest =>
    if IsPass b.toNat then (decodeUnits rest).map (b.toNat :: ·)
    else if 0x80 ≤ b.toNat then (decodeUnits rest).map ((dynamicOffset 0 + (b.toNat - 0x80)) :: ·)
    else if 0x01 ≤ b.toNat ∧ b.toNat ≤ 0x08 then
      match rest with
      | q :: rest' => (decodeUnits rest').map (quoted (b.toNat - 1) q.toNat :: ·)
      | [] => none
    else if b = squ then
      match rest with
      | hb :: lb :: rest' => (decodeUnits rest').map ((hb.toNat * 0x100 + lb.toNat) :: ·)
      | _ => none
    else none

/-- Encode one code unit below `0x10000`: pass or window-0 byte, `SQ0` for the
remaining ASCII controls, `SQU` otherwise. -/
def encodeUnit (u : Nat) : List UInt8 :=
  if IsPass u ∨ (0x80 ≤ u ∧ u ≤ 0xFF) then [UInt8.ofNat u]
  else if u < 0x80 then [0x01, UInt8.ofNat u]
  else [squ, UInt8.ofNat (u / 0x100), UInt8.ofNat (u % 0x100)]

/-- The constructive encoder. -/
def encode (s : String) : List UInt8 := (utf16 s).flatMap encodeUnit

end Silmaril.Formats.Compression.Scsu.Initial
