module

public import Silmaril.Formats.Grammar.Cpp.Defs
import Init.Data.List.Find

@[expose] public section

namespace Silmaril.Formats.Grammar.Cpp

theorem spelling_counts :
    (preprocessingOpOrPuncSpellings .cpp17).length = 70 ∧
      (preprocessingOpOrPuncSpellings .cpp20).length = 69 ∧
      preprocessingOperatorSpellings.length = 4 ∧
      cpp20OperatorOrPunctuatorSpellings.length = 65 := by decide +kernel

theorem spellings_nodup (edition : Edition) :
    (preprocessingOpOrPuncSpellings edition).Nodup ∧
      "" ∉ preprocessingOpOrPuncSpellings edition := by
  cases edition <;> decide +kernel

theorem canonicalSpelling_isSome_iff (edition : Edition) (spelling : String) :
    (canonicalSpelling? edition spelling).isSome ↔
      spelling ∈ preprocessingOpOrPuncSpellings edition := by
  by_cases h : spelling ∈ preprocessingOpOrPuncSpellings edition <;> simp [canonicalSpelling?, h]

theorem canonical_alternatives (edition : Edition) :
    ∀ entry ∈ digraphs ++ alternativeWords,
      canonicalSpelling? edition entry.1 = some entry.2 ∧
        canonicalSpelling? edition entry.2 = some entry.2 := by
  cases edition <;> decide +kernel

theorem preprocessingOpOrPunc_differences :
    ((preprocessingOpOrPuncSpellings .cpp17).filter
      fun spelling => !(preprocessingOpOrPuncSpellings .cpp20).contains spelling) =
      ["new", "delete"] ∧
    ((preprocessingOpOrPuncSpellings .cpp20).filter
      fun spelling => !(preprocessingOpOrPuncSpellings .cpp17).contains spelling) =
      ["<=>"] := by decide +kernel

/-- The complete three-way comparison spelling belongs to the C++20 token
production. Exact lookup in the C++17 inventory misses. -/
theorem three_way_comparison_spelling :
    "<=>" ∈ cpp20OperatorOrPunctuatorSpellings ∧
      canonicalSpelling? .cpp17 "<=>" = none ∧
      canonicalSpelling? .cpp20 "<=>" = some "<=>" := by decide +kernel

end Silmaril.Formats.Grammar.Cpp

end
