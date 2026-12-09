module

public import Silmaril.Formats.Grammar.C.Defs
import Init.Data.List.Find

@[expose] public section

namespace Silmaril.Formats.Grammar.C

theorem keyword_counts : (keywords .c99).length = 37 ∧
    (keywords .c11).length = 44 ∧ (keywords .c17).length = 44 := by decide +kernel

theorem punctuator_counts (edition : Edition) :
    (primaryPunctuators edition).length = 48 ∧ (digraphs edition).length = 6 ∧
      (punctuatorSpellings edition).length = 54 := by
  cases edition <;> decide +kernel

/-- Within each edition the combined spelling list has no repeats or empty key. -/
theorem token_spellings (edition : Edition) :
    let spellings := keywords edition ++ punctuatorSpellings edition
    spellings.Nodup ∧ "" ∉ spellings := by
  cases edition <;> decide +kernel

theorem c99_keywords_subset_c11 : keywords .c99 ⊆ keywords .c11 :=
  fun _ h => List.mem_append_left _ h

theorem c11_keywords_eq_c17 : keywords .c11 = keywords .c17 := rfl

theorem keyword_examples :
    "_Atomic" ∉ keywords .c99 ∧ "_Atomic" ∈ keywords .c11 ∧
      "_Imaginary" ∈ keywords .c17 ∧ "static_assert" ∉ keywords .c17 := by decide +kernel

theorem punctuator_spellings_eq_c99 (edition : Edition) :
    punctuatorSpellings edition = punctuatorSpellings .c99 := by cases edition <;> rfl

theorem digraph_targets_primary (edition : Edition) :
    (digraphs edition).map Prod.snd ⊆ primaryPunctuators edition := by
  cases edition <;> decide +kernel

theorem canonicalPunctuator_isSome_iff (edition : Edition) (spelling : String) :
    (canonicalPunctuator? edition spelling).isSome ↔ spelling ∈ punctuatorSpellings edition := by
  by_cases h : spelling ∈ primaryPunctuators edition <;>
    simp [canonicalPunctuator?, punctuatorSpellings, List.mem_append, h]

theorem digraph_examples (edition : Edition) :
    canonicalPunctuator? edition "<:" = some "[" ∧
      canonicalPunctuator? edition "%:" = some "#" ∧
      canonicalPunctuator? edition "%:%:" = some "##" := by
  cases edition <;> decide +kernel

theorem trigraph_keys (edition : Edition) :
    (trigraphs edition).length = 9 ∧ ((trigraphs edition).map Prod.fst).Nodup := by
  cases edition <;> decide +kernel

theorem trigraphs_phase1 (edition : Edition) :
    ∀ entry ∈ trigraphs edition,
      let spelling := String.ofList ['?', '?', entry.1]
      replaceTrigraphs edition spelling = String.singleton entry.2 ∧
        canonicalPunctuator? edition spelling = none := by
  cases edition <;> decide +kernel

theorem trigraph_context_examples (edition : Edition) :
    replaceTrigraphs edition "\"??/n\"" = "\"\\n\"" ∧
      replaceTrigraphs edition "// ??!" = "// |" ∧
      replaceTrigraphs edition "??/\n" = "\\\n" ∧
      replaceTrigraphs edition "???=??x??" = "?#??x??" ∧
      replaceTrigraphs edition "%:%:" = "%:%:" := by
  cases edition <;> decide +kernel

end Silmaril.Formats.Grammar.C

end
