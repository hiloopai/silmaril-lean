module

public import Silmaril.Formats.Grammar.C.Defs
public import Silmaril.Formats.Tokenization.Literal.Demo.C11

/-! Compare the existing literal C11 demo at the level of exact spellings. -/

@[expose] public section

namespace Silmaril.Formats.Grammar.C.Demo

open Silmaril.Formats.Tokenization.Literal.Demo

/-- The keys of the demo's ASCII keyword entries. -/
def keywordSpellings : List String :=
  C11.asciiKeywordEntries.map fun entry => String.ofList (entry.1.map Ascii.Checked.Char.toChar)

/-- The keys of the punctuator suffix in `C11.asciiEntries`. -/
def punctuatorSpellings : List String :=
  (C11.asciiEntries.drop C11.asciiKeywordEntries.length).map fun entry =>
    String.ofList (entry.1.map Ascii.Checked.Char.toChar)

theorem keywords_subset : keywordSpellings ⊆ keywords .c11 := by decide +kernel

theorem punctuators_subset : punctuatorSpellings ⊆ C.punctuatorSpellings .c11 := by decide +kernel

theorem strict_subset_examples :
    "_Atomic" ∈ keywords .c11 ∧ "_Atomic" ∉ keywordSpellings ∧
      "%:%:" ∈ C.punctuatorSpellings .c11 ∧ "%:%:" ∉ punctuatorSpellings := by decide +kernel

end Silmaril.Formats.Grammar.C.Demo

end
