module

public import Silmaril.Formats.Grammar.Cpp.Comparison.Defs
import Init.Data.List.Find

@[expose] public section

namespace Silmaril.Formats.Grammar.Cpp.Comparison

/-- All C punctuator spellings, including the preprocessing spellings, occur
in both drafts' `preprocessing-op-or-punc` productions. -/
theorem c_punctuators_subset_preprocessing (c : C.Edition) (cpp : Edition) :
    C.punctuatorSpellings c ⊆ preprocessingOpOrPuncSpellings cpp := by
  cases c <;> cases cpp <;> decide +kernel

/-- The portable profile is the exact intersection of the C spelling list
with N4861's `operator-or-punctuator` production, in C list order. -/
theorem portable_intersection (c : C.Edition) :
    ((C.punctuatorSpellings c).filter cpp20OperatorOrPunctuatorSpellings.contains) =
      portableSpellings c := by
  cases c <;> decide +kernel

theorem portable_counts (c : C.Edition) : (portableSpellings c).length = 50 := by
  cases c <;> decide +kernel

theorem portable_canonical_agreement (c : C.Edition) (cpp : Edition) :
    ∀ spelling ∈ portableSpellings c,
      canonicalSpelling? cpp spelling = C.canonicalPunctuator? c spelling := by
  cases c <;> cases cpp <;> decide +kernel

end Silmaril.Formats.Grammar.Cpp.Comparison

end
