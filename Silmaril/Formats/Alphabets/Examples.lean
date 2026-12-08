module

import Silmaril.Formats.Alphabets.Radix.Thms
import Silmaril.Formats.Alphabets.Cldr.Thms
import Silmaril.Formats.Alphabets.Japanese.Thms
import Silmaril.Formats.Alphabets.Semitic.Thms
import Silmaril.Formats.Alphabets.Phonetic.Thms

/-! Kernel-checked regressions for the alphabet catalog: lookups, rejections, coverage
and the decoder objects. -/

namespace Silmaril.Formats.Alphabets.Examples

open Silmaril.Formats.Alphabets Silmaril.Formats.TextDecoder

/-! ## Lookup and rejection -/

example : (Latin.hexLower.decode? "ff").map (·.map Fin.val) = some [15, 15] := by decide +kernel
example : Latin.hexLower.decode? "FF" = none := by decide +kernel
example : (Latin.alnum.index? 'z').map Fin.val = some 61 := by decide +kernel
example : Latin.Letter.ofChar? 'q' = some .Q ∧ Latin.Letter.ofChar? 'é' = none := by decide +kernel
example : Radix.base58Bitcoin.index? '0' = none ∧
    (Radix.base58Bitcoin.index? 'z').map Fin.val = some 57 := by
  decide +kernel
example : Radix.bech32.encode ((Radix.bech32.decode? "qpzry").getD []) = "qpzry" := by
  decide +kernel

/-! ## Codecs on catalog tables -/

example : Base32.encode Radix.crockfordRadix false [0xFF] = "ZW" := by decide +kernel
example : Base32.decode? Radix.crockfordRadix false "ZW" = some [0xFF] := by decide +kernel
example : Base32.encode Radix.zBase32Radix false [0x00] = "yy" := by decide +kernel
/-- Standard base64 spells these bytes `+/8`; IMAP replaces `/` by `,`. -/
example : Base64.encode Radix.imapBase64 false [0xFB, 0xFF] = "+,8" ∧
    Base64.encode Base64.Alphabet.std false [0xFB, 0xFF] = "+/8" := by decide +kernel
example : Base64.decode? Radix.bcryptBase64 false ".." = some [0] := by decide +kernel

/-! ## Coverage -/

example : Latin.alnum.covers "Base62" = true ∧ Latin.alnum.covers "base-62" = false := by
  decide +kernel
example : Japanese.gojuon.covers "さくら" = true ∧ Japanese.gojuon.covers "サクラ" = false := by
  decide +kernel
example : Japanese.gojuonKatakana.covers "サクラ" = true := by decide +kernel
example : Hebrew.withFinals.covers "שלום" = true ∧ Hebrew.letters.covers "שלום" = false := by
  decide +kernel
example : Arabic.hijai.covers "سلم" = true ∧ Arabic.hijai.covers "سلام" = true ∧
    Arabic.hijai.covers "مكتبة" = false := by decide +kernel
example : Phonetic.ipaLetters.covers "ɹɪŋ" = true ∧ Phonetic.ipaLetters.covers "ring" = false := by
  decide +kernel
example : Cldr.cs.main.covers "chata" = true ∧ Cldr.cs.main.covers "château" = false := by
  decide +kernel

/-! ## Decoder objects -/

example : Latin.decimal.toPChar.dec ⟨7, by decide⟩ = some '7' := by decide +kernel
example : Radix.base45.valueDec.dec ':' = some 44 := by decide +kernel
example : (Latin.decimalToHexUpper.ren ⟨9, by decide⟩).val = 9 := rfl
example : (Arabic.abjadiToHijai.hom.ren ⟨2, by decide⟩).val = 4 := by decide +kernel
example : CoversText Latin.hexUpper.toPChar.dec "C0FFEE" :=
  (Latin.hexUpper.coversText_iff).mpr (by decide +kernel)
example : ¬ CoversNul Hebrew.withFinals.toPChar.dec := by
  rw [Hebrew.withFinals.coversNul_iff]; decide +kernel
example : (charsToText.obj Latin.upper.toCharDecoder).obj.dec [⟨0, by decide⟩, ⟨25, by decide⟩] =
    "AZ" :=
  (Latin.upper.charsToText_dec _).trans (by decide +kernel)


/-- The segmentation decoder of a CLDR set, then the text decoder, round-trips. -/
example : (Cldr.cy.main.segmentDec.dec "ffordd").map (·.map Cldr.cy.main.get) =
    some ["ff", "o", "r", "dd"] := by decide +kernel
example : ∀ l, Cldr.cy.main.segmentDec.dec "ffordd" = some l →
    Cldr.cy.main.textDec.obj.dec l = "ffordd" :=
  fun _ h => Cldr.cy.main.textDec_segmentDec h
example : Latin.hexUpper.decodeDec.dec "C0" = some [⟨12, by decide⟩, ⟨0, by decide⟩] := by
  decide +kernel
example : Phonetic.extIpaNotation.segmentDec.dec "(m)" = none := by decide +kernel
example : Japanese.halfwidthKatakana.covers "ｻｸﾗ" = true ∧
    ("ｻｸﾗ".toList.map Japanese.widen) = "サクラ".toList := by decide +kernel

end Silmaril.Formats.Alphabets.Examples
