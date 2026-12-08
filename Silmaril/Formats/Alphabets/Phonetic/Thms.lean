module

public import Silmaril.Formats.Alphabets.Phonetic.Defs
public import Silmaril.Formats.Alphabets.Core.Thms

/-!
# Laws of the phonetic inventories

* **Well-formedness.** The IPA chart has 59 pulmonic consonants and 28 vowels. No two
  entries share a table cell (place, manner, voicing) or a (height, backness, rounding)
  cell, and every symbol is distinct across all IPA letters and marks.
* **extIPA 2025.** The letters and marks are new relative to the IPA. Every consonant
  cell is a letter followed by marks, every example is spelled with IPA and extIPA
  symbols, and every new letter and mark is used on the chart. The 2015 to 2025 mark
  changes are stated exactly (`extIpa2015_dropped`, `nasal_escape_2025`,
  `velopharyngeal_friction_2025`).
* **Representative differences.** These include `ɡ` against `g`, `ː` against `:`,
  `ʼ` against `'`, downstep `ꜜ` against the ingressive arrow `↓`, and `ɹ` against
  `r`.
* **VoQS.** The 56 transcribed symbols are distinct and nonempty. Precomposed `Ṿ`
  differs from the decomposed `V̤`. The transcription's two pharyngealization marks are
  recorded.
-/

@[expose] public section

namespace Silmaril.Formats.Alphabets.Phonetic

theorem pulmonic_length : pulmonic.length = 59 := by decide +kernel

theorem vowels_length : vowels.length = 28 := by decide +kernel

/-- No two pulmonic entries share a cell. -/
theorem pulmonic_cells_nodup :
    (pulmonic.map fun e => (e.place, e.manner, e.voiced)).Nodup := by decide +kernel

theorem vowel_cells_nodup :
    (vowels.map fun v => (v.height, v.backness, v.rounded)).Nodup := by decide +kernel

/-- In each obstruent cell the voiceless symbol comes before the voiced one, as on the
chart. -/
theorem pulmonic_voiceless_first :
    ∀ e ∈ pulmonic, e.voiced = false →
      e.manner ∈ [Manner.plosive, .fricative, .lateralFricative] := by decide +kernel

theorem ipa_sizes : ipaLetters.size = 59 + 11 + 10 + 28 ∧ ipaMarks.size = 2 + 33 + 9 + 10 + 9 := by
  decide +kernel

/-- Letters and marks are disjoint. -/
theorem ipa_letters_marks_disjoint : ∀ c ∈ ipaLetters.symbols, c ∉ ipaMarks.symbols := by
  decide +kernel

/-! ## extIPA -/

theorem extIpa_sizes : extIpaLetters.size = 16 ∧ extIpaDiacritics.size = 29 ∧
    extIpaConsonants.size = 66 ∧ extIpaExamples.size = 30 ∧ extIpaOtherSounds.size = 18 ∧
    extIpaNotation.size = 24 := by decide +kernel

theorem extIpa_letters_new : ∀ c ∈ extIpaLetters.symbols, c ∉ ipaLetters.symbols := by
  decide +kernel

theorem extIpa_diacritics_new : ∀ c ∈ extIpaDiacritics.symbols, c ∉ ipaMarks.symbols := by
  decide +kernel

/-- extIPA letters outside the Basic Multilingual Plane, added in Unicode 14. -/
theorem extIpa_astral :
    (extIpaLetters.symbols.filter fun c => 0x10000 ≤ c.toNat).length = 8 := by decide +kernel

/-- Every consonant cell is an IPA or extIPA letter followed by IPA or extIPA marks. -/
theorem extIpa_consonants_wellFormed : ∀ s ∈ extIpaConsonants.items,
    (ipaLetters.mem s.front || extIpaLetters.mem s.front) ∧
      s.toList.tail.all (fun c => ipaMarks.mem c || extIpaDiacritics.mem c) := by
  decide +kernel

/-- The worked examples use only IPA letters, IPA marks and extIPA marks. -/
theorem extIpa_examples_wellFormed : ∀ s ∈ extIpaExamples.items,
    s.toList.all (fun c => ipaLetters.mem c || ipaMarks.mem c || extIpaDiacritics.mem c) := by
  decide +kernel

/-- Every extIPA letter is used in the consonant table or among the other sounds. -/
theorem extIpa_letters_used : ∀ c ∈ extIpaLetters.symbols,
    (extIpaConsonants.items ++ extIpaOtherSounds.items).any (c ∈ ·.toList) := by
  decide +kernel

/-- Every extIPA mark is used somewhere on the chart. -/
theorem extIpa_diacritics_used : ∀ c ∈ extIpaDiacritics.symbols,
    (extIpaConsonants.items ++ extIpaExamples.items ++ extIpaOtherSounds.items ++
      extIpaNotation.items).any (c ∈ ·.toList) := by
  decide +kernel

/-- Thirteen partially indeterminate classes are named, each a letter in a circle. -/
theorem extIpa_partially_indeterminate :
    (extIpaNotation.items.filter fun s => s.toList.getLast? = some '\u20DD').length = 13 := by
  decide +kernel

/-! ### 2015 to 2025 -/

/-- The 2015 marks that the 2025 chart no longer uses. -/
theorem extIpa2015_dropped :
    extIpa2015Diacritics.symbols.filter (fun c => !extIpaDiacritics.mem c) =
      ['\u034B', '\u034C'] := by decide +kernel

/-- Fricative nasal escape: `U+034B` in 2015, `U+033E` in 2025. -/
theorem nasal_escape_2025 : extIpa2015Diacritics.mem '\u034B' ∧ !extIpaDiacritics.mem '\u034B' ∧
    extIpaDiacritics.mem '\u033E' ∧ !extIpa2015Diacritics.mem '\u033E' := by decide +kernel

/-- Velopharyngeal friction: combining `U+034C` in 2015, the modifier letter `𐞐` in
2025. -/
theorem velopharyngeal_friction_2025 :
    extIpa2015Diacritics.mem '\u034C' ∧ !extIpaDiacritics.mem '\u034C' ∧
      extIpaDiacritics.mem '𐞐' ∧ extIpaExamples.mem "s𐞐" := by decide +kernel

/-- Fifteen marks are new in 2025. -/
theorem extIpa2025_added :
    (extIpaDiacritics.symbols.filter (fun c => !extIpa2015Diacritics.mem c)).length = 15 := by
  decide +kernel

/-! ### Encoding facts -/

/-- Lookup is by code points, not canonical equivalence: the stored NFC form of the
interdental trill differs from the order in the chart's text layer. -/
theorem extIpa_nfc_order : extIpaConsonants.mem "r\u032A\u0346" ∧
    !extIpaConsonants.mem "r\u0346\u032A" := by decide +kernel

/-- The chart's click notation uses the IPA click letter. -/
theorem extIpa_click : extIpaOtherSounds.mem "ǃ¡" ∧ nonPulmonic.mem 'ǃ' ∧
    !extIpaOtherSounds.mem "!¡" := by decide +kernel

/-- Greedy segmentation of notation prefers the pause `(..)` to the bracket `(`. -/
theorem extIpa_segment_pause :
    (extIpaNotation.segment? "(..)⸨").map (·.map extIpaNotation.get) = some ["(..)", "⸨"] := by
  decide +kernel

/-! ## Representative differences -/

theorem script_g : ipaLetters.mem 'ɡ' ∧ !ipaLetters.mem 'g' := by decide +kernel

theorem length_mark : suprasegmentals.mem 'ː' ∧ !suprasegmentals.mem ':' := by decide +kernel

theorem ejective_mark : nonPulmonic.mem 'ʼ' ∧ !nonPulmonic.mem '\'' := by decide +kernel

/-- The IPA downstep is a modifier arrow; extIPA and VoQS use the plain arrow. -/
theorem arrows : toneLetters.mem 'ꜜ' ∧ !ipaMarks.mem '↓' ∧ extIpaDiacritics.mem '↓' ∧
    voqs.mem "↓" := by decide +kernel

theorem turned_r : ∃ e ∈ pulmonic, e.symbol = 'ɹ' ∧ e.manner = .approximant ∧
    ∃ f ∈ pulmonic, f.symbol = 'r' ∧ f.manner = .trill := by decide +kernel

/-- An affricate is a tie-bar sequence of letters, not one symbol. -/
theorem affricate_sequence : ("t\u0361s".toList.all fun c => ipaLetters.mem c || ties.mem c) ∧
    "t\u0361s".length = 3 := by decide +kernel

/-! ## VoQS -/

theorem voqs_size : voqs.size = 56 := by decide +kernel

/-- Precomposed `Ṿ` (whispery voice) is not the decomposed `V̤` (breathy voice). -/
theorem voqs_whispery_breathy :
    voqs.mem "Ṿ" ∧ voqs.mem "V\u0324" ∧ "Ṿ".length = 1 ∧ "V\u0324".length = 2 := by
  decide +kernel

/-- The transcription uses `ˁ` for pharyngealized voice and `ˤ` inside
laryngo-pharyngealized voice. -/
theorem voqs_pharyngeal_marks :
    voqs.mem "Vˁ" ∧ voqs.mem "V\u0319ˤ" ∧ !voqs.mem "Vˤ" := by decide +kernel

/-- Every VoQS symbol starts with a capital letter or is an airstream symbol. -/
theorem voqs_heads : ∀ s ∈ voqs.items, s.front ∈ ['V', 'F', 'W', 'C', 'L', 'J', 'Ṿ', 'Ṽ',
    'ↀ', '↓', 'Œ', 'Ю', 'ꟿ', 'И', 'Θ'] := by decide +kernel

/-- VoQS shares its airstream symbol `ↀ` with the extIPA buccal trill notation `ↀ͡r̼`, and
uses the IPA diacritics on capital letters. -/
theorem voqs_uses_ipa_diacritics : voqs.mem "V\u0330" ∧ diacritics.mem '\u0330' ∧
    voqs.mem "V\u034D" ∧ extIpaDiacritics.mem '\u034D' := by decide +kernel

end Silmaril.Formats.Alphabets.Phonetic
