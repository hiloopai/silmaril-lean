module

public import Silmaril.Formats.Alphabets.Semitic.Defs
public import Silmaril.Formats.Alphabets.Cldr.Thms

/-!
# Laws of the Arabic and Hebrew inventories

* The abjad types are faithfully spelled (`Letter.char` is injective).
* The abjadī order is a permutation of the hijāʾī order, and the numeral values
  increase strictly along it.
* The 28 Arabic letters are exactly the basic block letters minus hamza forms, tāʾ
  marbūṭa and alif maqṣūra.
* The CLDR 49 index sets are the abjad letters in hijāʾī order (Arabic) and the 22
  base letters (Hebrew). Every CLDR main letter that is not a combining mark lies in the
  block inventories.
* Hebrew base letters and final forms partition the code range U+05D0–U+05EA.
-/

@[expose] public section

namespace Silmaril.Formats.Alphabets

open CategoryTheory Silmaril.Formats.TextDecoder

namespace Arabic

theorem char_injective : Function.Injective Letter.char := by
  intro a b; revert a b; decide +kernel

theorem sizes : hijai.size = 28 ∧ abjadi.size = 28 ∧ basicLetters.size = 36 := by
  decide +kernel

theorem abjadOrder_perm : Letter.abjadOrder.Perm Letter.all ∧ Letter.abjadOrder ≠ Letter.all :=
  ⟨List.isPerm_iff.mp (by decide +kernel), by decide +kernel⟩

/-- Abjad values run 1–9, 10–90, 100–900, 1000 along the abjadī order. -/
theorem values_increasing : (Letter.abjadOrder.map Letter.value).Pairwise (· < ·) ∧
    Letter.abjadOrder.map Letter.value =
      [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 200, 300, 400,
        500, 600, 700, 800, 900, 1000] := by decide +kernel

/-- The basic block adds exactly hamza and its seats, tāʾ marbūṭa and alif maqṣūra. -/
theorem basic_minus_abjad :
    basicLetters.symbols.filter (fun c => !hijai.mem c) = ['ء', 'آ', 'أ', 'ؤ', 'إ', 'ئ', 'ة', 'ى'] ∧
      hijai.Sub basicLetters := by decide +kernel

theorem cldr_index : Cldr.ar.index.items = hijai.symbols.map Char.toString := by decide +kernel

/-- CLDR `ar` main letters are the basic letters plus eight combining vowel marks. -/
theorem cldr_main : ∀ s ∈ Cldr.ar.main.items,
    (∃ c ∈ basicLetters.symbols, s = c.toString) ∨ s ∈ (List.range' 0x064B 8 ++ [0x0670]).map
      (fun n => (Char.ofNat n).toString) := by decide +kernel

/-- Persian `پ` is not an Arabic letter here; CLDR lists it as auxiliary. -/
theorem persian_pe : !basicLetters.mem 'پ' ∧ Cldr.ar.auxiliary.mem "پ" := by decide +kernel

/-- The abjad decoders, and the renaming of the abjad into the basic block. -/
def hijaiToBasic : hijai.toCharDecoder ⟶ basicLetters.toCharDecoder :=
  hijai.sub basicLetters (by decide +kernel)

/-- Renaming between the two orders of the same letters. -/
def abjadiToHijai : abjadi.toInj ⟶ hijai.toInj := abjadi.subInj hijai (by decide +kernel)

end Arabic

namespace Hebrew

theorem char_injective : Function.Injective Letter.char := by
  intro a b; revert a b; decide +kernel

theorem withFinals_coversCodeRange : CoversCodeRange withFinals.toPChar.dec 0x05D0 0x05EA :=
  withFinals.coversCodeRange_of_coversRange (by decide +kernel)

/-- Base letters and final forms partition the block letters. -/
theorem partition : (letters.symbols ++ finals.symbols).Perm withFinals.symbols ∧
    finals.symbols = ['ך', 'ם', 'ן', 'ף', 'ץ'] :=
  ⟨List.isPerm_iff.mp (by decide +kernel), by decide +kernel⟩

/-- Each final form is the code point just before its base letter. -/
theorem final_before_base : ∀ l : Letter, ∀ c, l.final? = some c → c.toNat + 1 = l.char.toNat := by
  decide +kernel

theorem values : Letter.all.map Letter.value =
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 200, 300, 400] := by
  decide +kernel

theorem cldr_index : Cldr.he.index.items = letters.symbols.map Char.toString := by decide +kernel

theorem cldr_main : Cldr.he.main.items.Perm (withFinals.symbols.map Char.toString) :=
  List.isPerm_iff.mp (by decide +kernel)

def lettersToWithFinals : letters.toCharDecoder ⟶ withFinals.toCharDecoder :=
  letters.sub withFinals (by decide +kernel)

end Hebrew

end Silmaril.Formats.Alphabets
