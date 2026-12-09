module

public import Silmaril.Formats.Alphabets.Japanese.Defs
public import Silmaril.Formats.Alphabets.Core.Thms

/-!
# Laws of the kana inventories

* The block inventories are exact code ranges (`CoversCodeRange` witnesses). The
  unassigned U+3097 is outside them.
* Halfwidth katakana: the block U+FF65–U+FF9F, its `<narrow>` decompositions, which
  cover the 46 basic katakana, and the voiced-mark widening `ｶﾞ` ↦ `カ` U+3099.
* Gojūon is a subset of the hiragana letters, and its katakana image is a subset of the
  katakana letters.
* *Iroha* plus `ん` lists the same 48 kana as historical gojūon, in a different order.
* Katakana has four letters (`ヷ ヸ ヹ ヺ`) with no hiragana counterpart in the shift.
* Voiced kana are one code point after their base.
-/

@[expose] public section

namespace Silmaril.Formats.Alphabets.Japanese

open Silmaril.Formats.TextDecoder

theorem hiragana_coversCodeRange : CoversCodeRange hiraganaLetters.toPChar.dec 0x3041 0x3096 :=
  hiraganaLetters.coversCodeRange_of_coversRange (by decide +kernel)

theorem katakana_coversCodeRange : CoversCodeRange katakanaLetters.toPChar.dec 0x30A1 0x30FA :=
  katakanaLetters.coversCodeRange_of_coversRange (by decide +kernel)

theorem unassigned_outside : !hiraganaLetters.mem (Char.ofNat 0x3097) ∧
    !hiraganaMarks.mem (Char.ofNat 0x3097) := by decide +kernel

theorem gojuon_sub : gojuon.Sub hiraganaLetters ∧ gojuonKatakana.Sub katakanaLetters := by
  decide +kernel

theorem sizes : gojuon.size = 46 ∧ gojuonHistorical.size = 48 ∧ iroha.size = 47 ∧
    hiraganaLetters.size = 86 ∧ katakanaLetters.size = 90 := by decide +kernel

/-- Iroha with `ん` appended has the same kana as historical gojūon, in another order. -/
theorem iroha_perm : (iroha.symbols ++ ['ん']).Perm gojuonHistorical.symbols ∧
    iroha.symbols ++ ['ん'] ≠ gojuonHistorical.symbols := by
  refine ⟨List.isPerm_iff.mp (by decide +kernel), by decide +kernel⟩

/-- The katakana shift is a bijection from the hiragana letters onto the first 86
katakana letters, leaving `ヷ ヸ ヹ ヺ` (U+30F7–U+30FA) without a hiragana source. -/
theorem toKatakana_letters :
    hiraganaLetters.symbols.map toKatakana = katakanaLetters.symbols.take 86 ∧
      katakanaLetters.symbols.drop 86 = ['ヷ', 'ヸ', 'ヹ', 'ヺ'] := by decide +kernel

/-- A voiced kana is the next code point after its base, and the decomposed spelling is a
different string. -/
theorem voiced_ga : 'が'.toNat = 'か'.toNat + 1 ∧ "が" ≠ "か\u3099" ∧
    hiraganaMarks.mem '\u3099' := by decide +kernel

/-! ## Halfwidth katakana -/

theorem halfwidth_sizes : halfwidthKatakana.size = 59 ∧ halfwidthWide.size = 59 := by
  decide +kernel

/-- The block is exactly U+FF65–U+FF9F. -/
theorem halfwidth_coversCodeRange :
    CoversCodeRange halfwidthKatakana.toPChar.dec 0xFF65 0xFF9F :=
  halfwidthKatakana.coversCodeRange_of_coversRange (by decide +kernel)

/-- Every decomposition is a katakana letter or mark, or one of the two combining sound
marks. -/
theorem halfwidthWide_targets : ∀ c ∈ halfwidthWide.symbols,
    (katakanaLetters.mem c || katakanaMarks.mem c || c == '\u3099' || c == '\u309A') = true := by
  decide +kernel

/-- All 46 basic katakana have a halfwidth form. -/
theorem gojuonKatakana_sub_halfwidthWide : gojuonKatakana.Sub halfwidthWide := by
  decide +kernel

/-- There is no precomposed halfwidth `ガ`; `ｶﾞ` widens to `カ` with the combining mark. -/
theorem widen_voiced : "ｶﾞ".toList.map widen = ['カ', '\u3099'] ∧ !halfwidthWide.mem 'ガ' := by
  decide +kernel

end Silmaril.Formats.Alphabets.Japanese
