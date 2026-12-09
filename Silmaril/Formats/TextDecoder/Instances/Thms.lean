module

public import Silmaril.Formats.TextDecoder.Instances.Defs
public import Silmaril.Formats.TextDecoder.Coverage.Thms
public import Silmaril.Formats.TextDecoder.Char.Thms
import Silmaril.Proofs.Formats.TextDecoder.Instances

/-!
# Concrete character decoders: coverage and the inclusion diagram

Coverage facts (code point sets use the explicit interval semantics of
`Coverage.Defs`):

| decoder | `codes` | notes |
|---------|---------|-------|
| `natChar` | `scalarValues` | dense below `0xD800`, not below `0xD801`; dense on `[0xE000, 0x10FFFF]` |
| `uint8Latin1` | `Set.Iio 256` | injective, covers NUL |
| `asciiByte` | `Set.Iio 128` | a restriction of `uint8Latin1` |
| `uint16Char` | `Set.Iio 0x10000 ∩ scalarValues` | misses U+1F600 |
| `uint32Char`, `bitVecChar 21`, `utf8Codeword`, `singletonToken` | all scalar values | injective on their domains |
| `nulAlias` | all scalar values | NUL has two representations, every other character one |

Concrete renamings witnessing the diagram of `Char.Defs`:

* `ascii7Inj ⟶ latin1Inj` in `InjCharDecoder` (`ascii7ToLatin1`), unique by
  `subsingleton_hom`;
* `totalToPartial.obj latin1CharDec ⟶ uint32CharDec` (`latin1ToUInt32`),
  `uint16CharDec ⟶ uint32CharDec` and `uint32CharDec ⟶ natCharDec` in
  `PCharDecoder`;
* `asciiByteLax ⟶ latin1Lax` in the lax category (`asciiToLatin1Lax`), while
  there is **no** strict renaming from `asciiByte` into `latin1`
  (`isEmpty_asciiByte_hom_latin1`): the inclusion `strictToLax` is not full;
* `natCharFixed ⟶ nulAliasFixed` in `FixedDecoder ℕ (Option Char)` (`natToNulAlias`,
  the shift `n ↦ n + 1`) — a fixed-domain renaming that is not the identity;
* `width8To21 : width8 ⟶ width21` between bundled widths in `WidthDecoderCat Char`
  (`BitVec.setWidth`).
-/

@[expose] public section

namespace Silmaril.Formats.TextDecoder

open CategoryTheory

theorem natChar_eq_some_iff {n : ℕ} {c : Char} : natChar n = some c ↔ c.toNat = n :=
  Proofs.Formats.TextDecoder.natChar_eq_some_iff

theorem natChar_toNat (c : Char) : natChar c.toNat = some c :=
  Proofs.Formats.TextDecoder.natChar_toNat c

theorem natChar_of_lt {n : ℕ} (h : n < 0xD800) : natChar n = some (Char.ofNat n) :=
  Proofs.Formats.TextDecoder.natChar_of_lt h

theorem coversAllChars_natChar : CoversAllChars natChar :=
  Proofs.Formats.TextDecoder.coversAllChars_natChar

theorem codes_natChar : codes natChar = scalarValues :=
  Proofs.Formats.TextDecoder.codes_natChar

theorem injOnDom_natChar : InjOnDom natChar :=
  Proofs.Formats.TextDecoder.injOnDom_natChar

theorem denseBelow_codes_natChar : DenseBelow (codes natChar) 0xD800 :=
  Proofs.Formats.TextDecoder.denseBelow_codes_natChar

theorem not_denseBelow_codes_natChar : ¬ DenseBelow (codes natChar) 0xD801 :=
  Proofs.Formats.TextDecoder.not_denseBelow_codes_natChar

theorem denseOnIcc_codes_natChar : DenseOnIcc (codes natChar) 0xE000 0x10FFFF :=
  Proofs.Formats.TextDecoder.denseOnIcc_codes_natChar

theorem toNat_uint8Latin1 (b : UInt8) : (uint8Latin1 b).toNat = b.toNat :=
  Proofs.Formats.TextDecoder.toNat_uint8Latin1 b

theorem uint8Latin1_injective : Function.Injective uint8Latin1 :=
  Proofs.Formats.TextDecoder.uint8Latin1_injective

theorem codes_uint8Latin1 : codes (some ∘ uint8Latin1) = Set.Iio 256 :=
  Proofs.Formats.TextDecoder.codes_uint8Latin1

theorem coversNul_uint8Latin1 : CoversNul (some ∘ uint8Latin1) :=
  Proofs.Formats.TextDecoder.coversNul_uint8Latin1

theorem asciiByte_extends_latin1 : Extends asciiByte (some ∘ uint8Latin1) :=
  Proofs.Formats.TextDecoder.asciiByte_extends_latin1

theorem asciiByte_reject : asciiByte 0x80 = none :=
  Proofs.Formats.TextDecoder.asciiByte_reject

theorem codes_asciiByte : codes asciiByte = Set.Iio 128 :=
  Proofs.Formats.TextDecoder.codes_asciiByte

theorem codes_uint16Char : codes uint16Char = Set.Iio 0x10000 ∩ scalarValues :=
  Proofs.Formats.TextDecoder.codes_uint16Char

theorem uint16Char_misses_astral : Char.ofNat 0x1F600 ∉ covered uint16Char :=
  Proofs.Formats.TextDecoder.uint16Char_misses_astral

theorem coversAllChars_uint32Char : CoversAllChars uint32Char :=
  Proofs.Formats.TextDecoder.coversAllChars_uint32Char

theorem coversAllChars_bitVecChar21 : CoversAllChars (bitVecChar 21) :=
  Proofs.Formats.TextDecoder.coversAllChars_bitVecChar21

theorem toNat_ascii7 (v : BitVec 7) : (ascii7 v).toNat = v.toNat :=
  Proofs.Formats.TextDecoder.toNat_ascii7 v

theorem ascii7_injective : Function.Injective ascii7 :=
  Proofs.Formats.TextDecoder.ascii7_injective

theorem utf8Codeword_encode (c : Char) : utf8Codeword (String.utf8EncodeChar c) = some c :=
  Proofs.Formats.TextDecoder.utf8Codeword_encode c

theorem utf8Codeword_eq_some_iff {b : List UInt8} {c : Char} :
    utf8Codeword b = some c ↔ b = String.utf8EncodeChar c :=
  Proofs.Formats.TextDecoder.utf8Codeword_eq_some_iff

theorem coversAllChars_utf8Codeword : CoversAllChars utf8Codeword :=
  Proofs.Formats.TextDecoder.coversAllChars_utf8Codeword

theorem injOnDom_utf8Codeword : InjOnDom utf8Codeword :=
  Proofs.Formats.TextDecoder.injOnDom_utf8Codeword

theorem singletonToken_eq_some_iff {s : String} {c : Char} :
    singletonToken s = some c ↔ s.toList = [c] :=
  Proofs.Formats.TextDecoder.singletonToken_eq_some_iff

theorem coversAllChars_singletonToken : CoversAllChars singletonToken :=
  Proofs.Formats.TextDecoder.coversAllChars_singletonToken

theorem injOnDom_singletonToken : InjOnDom singletonToken :=
  Proofs.Formats.TextDecoder.injOnDom_singletonToken

theorem coversNul_nulAlias : CoversNul nulAlias :=
  Proofs.Formats.TextDecoder.coversNul_nulAlias

theorem nulAlias_one : nulAlias 1 = some (Char.ofNat 0) :=
  Proofs.Formats.TextDecoder.nulAlias_one

theorem not_uniqueRep_nul : ¬ UniqueRep nulAlias (Char.ofNat 0) :=
  Proofs.Formats.TextDecoder.not_uniqueRep_nul

theorem not_injOnDom_nulAlias : ¬ InjOnDom nulAlias :=
  Proofs.Formats.TextDecoder.not_injOnDom_nulAlias

theorem uniqueRep_nulAlias {c : Char} (hc : c ≠ Char.ofNat 0) : UniqueRep nulAlias c :=
  Proofs.Formats.TextDecoder.uniqueRep_nulAlias hc

/-! ## Concrete renamings -/

/-- `ascii7` as an injective character decoder. -/
def ascii7Inj : InjCharDecoder := ⟨ascii7CharDec, ascii7_injective⟩

/-- `uint8Latin1` as an injective character decoder. -/
def latin1Inj : InjCharDecoder := ⟨latin1CharDec, uint8Latin1_injective⟩

theorem uint8Latin1_ofNat_toNat (v : BitVec 7) :
    uint8Latin1 (UInt8.ofNat v.toNat) = ascii7 v := by
  have h : (UInt8.ofNat v.toNat).toNat = v.toNat := by
    rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by have := v.isLt; omega)
  rw [uint8Latin1, h]; rfl

/-- 7-bit ASCII is a renamed part of Latin-1. -/
def ascii7ToLatin1 : ascii7Inj ⟶ latin1Inj :=
  ObjectProperty.homMk ⟨fun v => UInt8.ofNat v.toNat, uint8Latin1_ofNat_toNat⟩

theorem natChar_uint8 (b : UInt8) : natChar b.toNat = some (uint8Latin1 b) :=
  natChar_of_lt (by have := b.toNat_lt; omega)

/-- Latin-1, as a partial decoder, is a renamed part of UTF-32. -/
def latin1ToUInt32 : totalToPartial.obj latin1CharDec ⟶ uint32CharDec :=
  ⟨UInt8.toUInt32, fun (b : UInt8) =>
    (congrArg natChar (UInt8.toNat_toUInt32 b)).trans (natChar_uint8 b)⟩

/-- UCS-2 is a renamed part of UTF-32 (rejections go to rejections). -/
def uint16ToUInt32 : uint16CharDec ⟶ uint32CharDec :=
  ⟨UInt16.toUInt32, fun (u : UInt16) => congrArg natChar (UInt16.toNat_toUInt32 u)⟩

/-- UTF-32 code units are code points. -/
def uint32ToNat : uint32CharDec ⟶ natCharDec := ⟨UInt32.toNat, fun _ => rfl⟩

/-- ASCII bytes extend to Latin-1 laxly, by the identity renaming. -/
def asciiToLatin1Lax : asciiByteLax ⟶ latin1Lax := ⟨id, asciiByte_extends_latin1⟩

/-- ... but not strictly: `asciiByte` rejects `0x80`, which Latin-1 decodes. -/
theorem isEmpty_asciiByte_hom_latin1 :
    IsEmpty ((⟨UInt8, asciiByte⟩ : PCharDecoder) ⟶ totalToPartial.obj latin1CharDec) :=
  isEmpty_hom_of_reject (X := ⟨UInt8, asciiByte⟩) (a := 0x80) asciiByte_reject latin1CharDec

/-- `natChar` in the fixed-domain category on `ℕ`. -/
def natCharFixed : FixedDecoder ℕ (Option Char) := natChar

/-- `nulAlias` in the fixed-domain category on `ℕ`. -/
def nulAliasFixed : FixedDecoder ℕ (Option Char) := nulAlias

/-- A non-identity renaming between fixed-domain decoders on `ℕ`. -/
def natToNulAlias : natCharFixed ⟶ nulAliasFixed :=
  InducedCategory.homMk ⟨fun n => n + 1, fun _ => rfl⟩

theorem bitVecChar_setWidth (v : BitVec 8) : bitVecChar 21 (v.setWidth 21) = bitVecChar 8 v := by
  unfold bitVecChar
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := v.isLt; omega)]

/-- The bundled 8-bit code point decoder, as an object. -/
def width8 : WidthDecoderCat Char := (⟨8, bitVecChar 8⟩ : WidthDecoder Char)

/-- The bundled 21-bit code point decoder, as an object. -/
def width21 : WidthDecoderCat Char := unicodeWidth

/-- Zero-extension between bundled fixed-width decoders. -/
def width8To21 : width8 ⟶ width21 :=
  InducedCategory.homMk ⟨fun v => v.setWidth 21, bitVecChar_setWidth⟩

end Silmaril.Formats.TextDecoder
