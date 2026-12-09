module

public import Silmaril.Formats.TextDecoder.Char.Defs
public import Silmaril.Formats.TextDecoder.Coverage.Defs
public import Silmaril.Encoding.Unicode

/-!
# Concrete character decoders

Fixed-domain character decoders, one per source alphabet named in the design:

| decoder | type | kind |
|---------|------|------|
| `natChar` | `ℕ → Option Char` | partial; code point to scalar value |
| `uint32Char` | `UInt32 → Option Char` | partial; UTF-32 code unit |
| `uint16Char` | `UInt16 → Option Char` | partial; UCS-2 (BMP without surrogates) |
| `uint8Latin1` | `UInt8 → Char` | total, injective; ISO-8859-1 |
| `asciiByte` | `UInt8 → Option Char` | partial; bytes `< 0x80` |
| `bitVecChar n` | `BitVec n → Option Char` | partial; fixed width `n` |
| `ascii7` | `BitVec 7 → Char` | total, injective; 7-bit ASCII |
| `unicodeWidth` | `WidthDecoder Char` | the bundled pair `(21, bitVecChar 21)` |
| `utf8Codeword` | `List UInt8 → Option Char` | partial; one UTF-8 codeword |
| `singletonToken` | `String → Option Char` | partial; a one-character token |
| `nulAlias` | `ℕ → Option Char` | partial, **not** injective: NUL twice |

`utf8Codeword` and `singletonToken` decode one *token* (codeword) into one
character.  A whole-string transformation such as Punycode
(`Silmaril.Encoding.Punycode`) is not a character decoder: it is a string
decoder and belongs with `Silmaril.Formats.TextDecoder.String`.

The `…Dec` objects package them as objects of `CharDecoder`/`PCharDecoder`,
and `Thms` gives concrete renamings between them, witnessing the inclusion
diagram of `Char.Defs`.
-/

@[expose] public section

namespace Silmaril.Formats.TextDecoder

/-- A natural number decodes to the scalar value with that code point;
surrogates and numbers `≥ 0x110000` are rejected. -/
def natChar (n : ℕ) : Option Char := if n.isValidChar then some (Char.ofNat n) else none

/-- A UTF-32 code unit. -/
def uint32Char (u : UInt32) : Option Char := natChar u.toNat

/-- A UCS-2 code unit: the Basic Multilingual Plane without surrogates. -/
def uint16Char (u : UInt16) : Option Char := natChar u.toNat

/-- ISO-8859-1: every byte is the code point of the same value. -/
def uint8Latin1 (b : UInt8) : Char := Char.ofNat b.toNat

/-- ASCII bytes (`< 0x80`). -/
def asciiByte (b : UInt8) : Option Char :=
  if b.toNat < 0x80 then some (Char.ofNat b.toNat) else none

/-- A fixed-width bit vector read as a code point. -/
def bitVecChar (n : ℕ) (v : BitVec n) : Option Char := natChar v.toNat

/-- 7-bit ASCII. -/
def ascii7 (v : BitVec 7) : Char := Char.ofNat v.toNat

/-- The bundled 21-bit code point decoder. -/
def unicodeWidth : WidthDecoder Char := ⟨21, bitVecChar 21⟩

/-- One UTF-8 codeword decodes to its character; anything else is rejected. -/
def utf8Codeword (b : List UInt8) : Option Char :=
  match Unicode.utf8? b with
  | some s => match s.toList with
    | [c] => some c
    | _ => none
  | none => none

/-- A token consisting of exactly one character decodes to that character. -/
def singletonToken (s : String) : Option Char :=
  match s.toList with
  | [c] => some c
  | _ => none

/-- A non-injective decoder: `0` and `1` both decode to NUL, and `n + 1` to
the scalar value `n`.  Every other character is uniquely represented. -/
def nulAlias : ℕ → Option Char
  | 0 => some (Char.ofNat 0)
  | n + 1 => natChar n

/-! ## As objects of the decoder categories -/

/-- `natChar` as a partial character decoder. -/
def natCharDec : PCharDecoder := ⟨ℕ, natChar⟩

/-- `uint32Char` as a partial character decoder. -/
def uint32CharDec : PCharDecoder := ⟨UInt32, uint32Char⟩

/-- `uint16Char` as a partial character decoder. -/
def uint16CharDec : PCharDecoder := ⟨UInt16, uint16Char⟩

/-- `uint8Latin1` as a total character decoder. -/
def latin1CharDec : CharDecoder := ⟨UInt8, uint8Latin1⟩

/-- `ascii7` as a total character decoder. -/
def ascii7CharDec : CharDecoder := ⟨BitVec 7, ascii7⟩

/-- `asciiByte` as a partial decoder with lax renamings. -/
def asciiByteLax : LaxCharDecoder := ⟨⟨UInt8, asciiByte⟩⟩

/-- `uint8Latin1` as a partial decoder with lax renamings. -/
def latin1Lax : LaxCharDecoder := ⟨⟨UInt8, some ∘ uint8Latin1⟩⟩

end Silmaril.Formats.TextDecoder
