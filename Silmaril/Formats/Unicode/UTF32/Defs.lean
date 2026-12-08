module

public import Silmaril.Formats.Unicode.CodePoint.Defs
public import Silmaril.Formats.Utf16.Defs

/-!
# UTF-32

The UTF-32 encoding form (§3.9 D90) is fixed-width: a scalar value is the single 32-bit code
unit of the same value. Lean's `Char` *is* such a code unit with a validity proof
(`Char.val : UInt32`), so the encoding form is `Char.val` and decoding is the validity check
`UInt32.isValidChar` (code units `D800..DFFF` and above `10FFFF` are ill-formed).

* `encodeChar`, `encodeChars`, `decodeUnit?`, `decode?`: the encoding form.
* `unitBytes`, `serialize`, `units`: UTF-32BE and UTF-32LE byte order (§3.10 D99–D100), reusing
  `Silmaril.Formats.Utf16.Endian`. `units` fails unless the length is a multiple of four.
* `encodeBytes e`, `decodeBytes e`: the explicit-endian schemes UTF-32BE/UTF-32LE, in which an
  initial `00 00 FE FF` / `FF FE 00 00` is the character `U+FEFF` and is kept.
* `decodeScheme`: the UTF-32 encoding scheme (D101): an initial byte-order mark
  `00 00 FE FF` (big-endian) or `FF FE 00 00` (little-endian) is removed and selects the byte
  order; without one the text is big-endian. `encodeBytes .big` without a mark reads back
  exactly when the text does not start with `U+FEFF` (`U+FFFE` cannot be confused with the
  little-endian mark here, unlike UTF-16: `FF FE 00 00` big-endian is `FFFE0000`, not a
  scalar value).

References (`references.bib`): `unicode-16-ch03` (§3.9 D90, §3.10 D99–D101). Lemmas:
`Silmaril.Formats.Unicode.UTF32.Thms`.
-/

@[expose] public section

namespace Silmaril.Formats.Unicode.UTF32

open Silmaril.Formats.Utf16 (Endian)

/-- The UTF-32 code unit of a number (the number itself). -/
def encodeNat (v : Nat) : UInt32 := UInt32.ofNat v

/-- The UTF-32 code unit of a scalar value. -/
def encodeChar (c : Char) : UInt32 := c.val

/-- UTF-32 of a scalar-value string. -/
def encodeChars (cs : List Char) : List UInt32 := cs.map encodeChar

/-- The scalar value of a UTF-32 code unit; `none` for surrogates and values above `10FFFF`. -/
def decodeUnit? (u : UInt32) : Option Char := if h : u.isValidChar then some ⟨u, h⟩ else none

/-- A whole code-unit sequence as strict UTF-32. -/
def decode? (us : List UInt32) : Option (List Char) := us.mapM decodeUnit?

/-- The four bytes of a code unit in the given byte order. -/
def unitBytes : Endian → UInt32 → List UInt8
  | .big, u => [UInt8.ofNat (u.toNat / 0x1000000 % 0x100), UInt8.ofNat (u.toNat / 0x10000 % 0x100),
      UInt8.ofNat (u.toNat / 0x100 % 0x100), UInt8.ofNat (u.toNat % 0x100)]
  | .little, u => [UInt8.ofNat (u.toNat % 0x100), UInt8.ofNat (u.toNat / 0x100 % 0x100),
      UInt8.ofNat (u.toNat / 0x10000 % 0x100), UInt8.ofNat (u.toNat / 0x1000000 % 0x100)]

/-- The bytes of a code-unit sequence. -/
def serialize (e : Endian) (us : List UInt32) : List UInt8 := us.flatMap (unitBytes e)

/-- The code unit of four bytes in the given byte order. -/
def readUnit : Endian → UInt8 → UInt8 → UInt8 → UInt8 → UInt32
  | .big, a, b, c, d =>
    UInt32.ofNat (a.toNat * 0x1000000 + b.toNat * 0x10000 + c.toNat * 0x100 + d.toNat)
  | .little, a, b, c, d =>
    UInt32.ofNat (d.toNat * 0x1000000 + c.toNat * 0x10000 + b.toNat * 0x100 + a.toNat)

/-- Read bytes as code units; `none` unless the length is a multiple of four. -/
def units (e : Endian) : List UInt8 → Option (List UInt32)
  | [] => some []
  | a :: b :: c :: d :: t => (units e t).map (readUnit e a b c d :: ·)
  | _ => none

/-- Strict UTF-32BE (`.big`) or UTF-32LE (`.little`) bytes. -/
def encodeBytes (e : Endian) (cs : List Char) : List UInt8 := serialize e (encodeChars cs)

/-- Strict UTF-32BE or UTF-32LE decoding (no byte-order-mark handling). -/
def decodeBytes (e : Endian) (bs : List UInt8) : Option (List Char) := (units e bs).bind decode?

/-- The byte-order mark `U+FEFF` in the given byte order. -/
def bom : Endian → List UInt8
  | .big => [0x00, 0x00, 0xFE, 0xFF]
  | .little => [0xFF, 0xFE, 0x00, 0x00]

/-- The UTF-32 encoding scheme with a byte-order mark. -/
def encodeSchemeBOM (e : Endian) (cs : List Char) : List UInt8 := bom e ++ encodeBytes e cs

/-- The UTF-32 encoding scheme (D101): a leading byte-order mark selects the byte order and is
not part of the text; without one the text is big-endian. -/
def decodeScheme (bs : List UInt8) : Option (List Char) :=
  if bs.take 4 = bom .big then decodeBytes .big (bs.drop 4)
  else if bs.take 4 = bom .little then decodeBytes .little (bs.drop 4)
  else decodeBytes .big bs

end Silmaril.Formats.Unicode.UTF32

end
