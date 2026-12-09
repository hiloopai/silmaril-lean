module

public import Silmaril.Formats.Grammar.Vhdl2019.Defs
import Init.Data.List.Find

@[expose] public section

namespace Silmaril.Formats.Grammar.Vhdl2019

theorem delimiter_counts :
    (delimiterSpellings .single).length = 21 ∧
      (delimiterSpellings .compound).length = 16 := by decide +kernel

/-- The delimiter classes have no repeated or empty spellings, including across classes. -/
theorem delimiter_spellings :
    let spellings := delimiterSpellings .single ++ delimiterSpellings .compound
    spellings.Nodup ∧ "" ∉ spellings := by decide +kernel

theorem delimiter_lengths :
    (∀ spelling ∈ delimiterSpellings .single, spelling.length = 1) ∧
      (∀ spelling ∈ delimiterSpellings .compound, spelling.length = 2 ∨ spelling.length = 3) := by
  decide +kernel

theorem classifyDelimiter_eq_some_iff (spelling : String) (kind : DelimiterClass) :
    classifyDelimiter? spelling = some kind ↔ spelling ∈ delimiterSpellings kind := by
  by_cases h : spelling ∈ delimiterSpellings .single
  · have hc : spelling ∉ delimiterSpellings .compound :=
      fun hm => (List.nodup_append.mp delimiter_spellings.1).2.2 spelling h spelling hm rfl
    cases kind <;> simp [classifyDelimiter?, h, hc]
  · cases kind <;> simp [classifyDelimiter?, h]

theorem symbolic_operator_spellings :
    symbolicOperatorSpellings.Nodup ∧
      symbolicOperatorSpellings ⊆ delimiterSpellings .single ++ delimiterSpellings .compound := by
  decide +kernel

end Silmaril.Formats.Grammar.Vhdl2019

end
