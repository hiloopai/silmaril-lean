module

public import Silmaril.Formats.Unicode.CodePoint.Defs

/-!
# UTF-8 as a variable-width code on code points

UTF-8 factors as `Char → Nat → List UInt8`: a scalar value is a number (`Char.toNat`), and
the *bit distribution* of Table 3-6 of the Unicode Standard writes a number below `110000` as
one to four bytes:

| code point          | bytes                                   |
|---------------------|-----------------------------------------|
| `0000..007F`        | `0xxxxxxx`                              |
| `0080..07FF`        | `110yyyyy 10xxxxxx`                     |
| `0800..FFFF`        | `1110zzzz 10yyyyyy 10xxxxxx`            |
| `10000..10FFFF`     | `11110uuu 10uuzzzz 10yyyyyy 10xxxxxx`   |

This is a prefix code with self-synchronizing continuation bytes, not an unsigned LEB128-style
base-128 varint: the lead byte announces the width, and no number has two encodings.

* `encodeNat`: Table 3-6 on any number below `110000`, the same formula as Lean core's
  `String.utf8EncodeChar` (so `encodeChar c = String.utf8EncodeChar c` holds by `rfl`).
* **Strict UTF-8** is `encodeNat` on scalar values (`encodeChar`, `encodeChars`); its byte
  sequences are those of Table 3-7.
* **Generalized UTF-8** is `encodeNat` on all code points (`encodeCP`, `encode`), surrogates
  included: `U+D800..U+DFFF` become `ED A0..BF 80..BF`. This is the "generalized UTF-8" of the
  WTF-8 specification (§5, Table 3), the base of `Silmaril.Formats.Unicode.WTF8`. It is *not* CESU-8 or
  Modified UTF-8: supplementary code points still take four bytes, and `U+0000` is `00`.
* `decodeOne`: one codeword of generalized UTF-8, returning the rest of the stream. The table is
  Table 3-7 with the `ED` row widened from `80..9F` to `80..BF` (encoded surrogates). Overlong
  forms (`C0`, `C1`, `E0 80..9F`, `F0 80..8F`), values above `10FFFF` (`F4 90..BF`,
  `F5..FF`), stray continuation bytes and truncated sequences are rejected.
* `decodeOneStrict`: one codeword of strict UTF-8 (a surrogate codeword is rejected).
* `decode`: a whole byte string as generalized UTF-8, `decodeStrict` as strict UTF-8.

References (`references.bib`): `unicode-16-ch03` (§3.9 D92, Tables 3-6 and 3-7), `rfc3629`,
`wtf8-spec` (§5). Lemmas: `Silmaril.Formats.Unicode.UTF8.Thms`.
-/

@[expose] public section

namespace Silmaril.Formats.Unicode

/-- A code point from a number, `none` outside the codespace. -/
def CodePoint.ofNat? (n : Nat) : Option CodePoint :=
  if h : n < 0x110000 then some ⟨n, h⟩ else none

namespace UTF8

/-- The number of bytes of the UTF-8 encoding of `n` (Table 3-6). -/
def width (n : Nat) : Nat :=
  if n ≤ 0x7F then 1 else if n ≤ 0x7FF then 2 else if n ≤ 0xFFFF then 3 else 4

/-- Table 3-6 on a number below `110000`, in Lean core's arithmetic form
(`String.utf8EncodeChar`). Surrogate values are encoded like any other three-byte value. -/
def encodeNat (v : Nat) : List UInt8 :=
  if v ≤ 0x7F then [UInt8.ofNat v]
  else if v ≤ 0x7FF then
    [UInt8.ofNat (v / 64 % 0x20 + 0xC0), UInt8.ofNat (v % 0x40 + 0x80)]
  else if v ≤ 0xFFFF then
    [UInt8.ofNat (v / 4096 % 0x10 + 0xE0), UInt8.ofNat (v / 64 % 0x40 + 0x80),
      UInt8.ofNat (v % 0x40 + 0x80)]
  else
    [UInt8.ofNat (v / 262144 % 0x08 + 0xF0), UInt8.ofNat (v / 4096 % 0x40 + 0x80),
      UInt8.ofNat (v / 64 % 0x40 + 0x80), UInt8.ofNat (v % 0x40 + 0x80)]

/-- Generalized UTF-8 of one code point (surrogates allowed). -/
def encodeCP (cp : CodePoint) : List UInt8 := encodeNat cp.val

/-- Strict UTF-8 of one scalar value: `encodeNat ∘ Char.toNat`. -/
def encodeChar (c : Char) : List UInt8 := encodeNat c.toNat

/-- Generalized UTF-8 of a code-point string. -/
def encode (cps : List CodePoint) : List UInt8 := cps.flatMap encodeCP

/-- Strict UTF-8 of a scalar-value string. -/
def encodeChars (cs : List Char) : List UInt8 := cs.flatMap encodeChar

/-- A continuation byte `80..BF`. -/
def isCont (b : UInt8) : Bool := 0x80 ≤ b.toNat && b.toNat ≤ 0xBF

/-- The allowed second bytes after a three-byte lead `E0..EF` in generalized UTF-8: `A0..BF`
after `E0` (no overlongs), `80..BF` otherwise (the `ED` row includes the surrogates). -/
def second3 (lead b : Nat) : Bool :=
  if lead = 0xE0 then 0xA0 ≤ b && b ≤ 0xBF else 0x80 ≤ b && b ≤ 0xBF

/-- The allowed second bytes after a four-byte lead `F0..F4` (Table 3-7): `90..BF` after `F0`,
`80..8F` after `F4`, `80..BF` otherwise. -/
def second4 (lead b : Nat) : Bool :=
  if lead = 0xF0 then 0x90 ≤ b && b ≤ 0xBF
  else if lead = 0xF4 then 0x80 ≤ b && b ≤ 0x8F
  else 0x80 ≤ b && b ≤ 0xBF

/-- One generalized UTF-8 codeword as a number, and the rest of the stream. -/
def decodeNat : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b0 :: r =>
    let x := b0.toNat
    if x ≤ 0x7F then some (x, r)
    else if 0xC2 ≤ x ∧ x ≤ 0xDF then
      match r with
      | b1 :: r => if isCont b1 then some ((x % 32) * 64 + b1.toNat % 64, r) else none
      | [] => none
    else if 0xE0 ≤ x ∧ x ≤ 0xEF then
      match r with
      | b1 :: b2 :: r =>
        if second3 x b1.toNat && isCont b2 then
          some ((x % 16) * 4096 + (b1.toNat % 64) * 64 + b2.toNat % 64, r)
        else none
      | _ => none
    else if 0xF0 ≤ x ∧ x ≤ 0xF4 then
      match r with
      | b1 :: b2 :: b3 :: r =>
        if second4 x b1.toNat && isCont b2 && isCont b3 then
          some ((x % 8) * 262144 + (b1.toNat % 64) * 4096 + (b2.toNat % 64) * 64 +
            b3.toNat % 64, r)
        else none
      | _ => none
    else none

/-- One generalized UTF-8 codeword at the head of a byte stream, and the rest. -/
def decodeOne (bs : List UInt8) : Option (CodePoint × List UInt8) :=
  match decodeNat bs with
  | some (n, r) => (CodePoint.ofNat? n).map (·, r)
  | none => none

/-- One strict UTF-8 codeword at the head of a byte stream, and the rest: a surrogate codeword
(`ED A0..BF 80..BF`) is rejected. -/
def decodeOneStrict (bs : List UInt8) : Option (Char × List UInt8) :=
  match decodeOne bs with
  | some (cp, r) => cp.toChar?.map (·, r)
  | none => none

/-- Decode at most `fuel` codewords; `decode` passes the byte length, which suffices because
every codeword has at least one byte. -/
def decodeFuel : Nat → List UInt8 → Option (List CodePoint)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bs@(_ :: _) =>
    match decodeOne bs with
    | some (cp, r) => (decodeFuel fuel r).map (cp :: ·)
    | none => none

/-- A whole byte string as generalized UTF-8. -/
def decode (bs : List UInt8) : Option (List CodePoint) := decodeFuel bs.length bs

/-- A whole byte string as strict UTF-8: generalized UTF-8 without surrogate code points. -/
def decodeStrict (bs : List UInt8) : Option (List Char) := (decode bs).bind toScalars?

end UTF8

end Silmaril.Formats.Unicode

end
