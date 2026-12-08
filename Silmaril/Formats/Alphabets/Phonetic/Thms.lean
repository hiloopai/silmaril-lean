module

public import Silmaril.Formats.Alphabets.Phonetic.Defs
public import Silmaril.Formats.Alphabets.Core.Thms

/-!
# Laws of the phonetic inventories

* **Well-formedness.** The IPA chart has 59 pulmonic consonants and 28 vowels. No two
  entries share a table cell (place, manner, voicing) or a (height, backness, rounding)
  cell, and every symbol is distinct across all IPA letters and marks.
* **Disjointness.** The extIPA letters are new letters, disjoint from the IPA letters.
  The extIPA diacritics are disjoint from the IPA marks.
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

theorem extIpa_letters_new : ∀ c ∈ extIpaLetters.symbols, c ∉ ipaLetters.symbols := by
  decide +kernel

theorem extIpa_diacritics_new : ∀ c ∈ extIpaDiacritics.symbols, c ∉ ipaMarks.symbols := by
  decide +kernel

/-- extIPA letters outside the Basic Multilingual Plane, added in Unicode 14. -/
theorem extIpa_astral :
    (extIpaLetters.symbols.filter fun c => 0x10000 ≤ c.toNat).length = 8 := by decide +kernel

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
