module

public import Silmaril.Formats.Grammar.C.Defs
public import Silmaril.Formats.Grammar.Cpp.Defs

@[expose] public section

namespace Silmaril.Formats.Grammar.Cpp.Comparison

/-- The C punctuator spellings shared with C++ outside the preprocessing
operator list in N4861. This profile includes the four delimiter digraphs.
It compares complete spellings and their canonical forms. -/
def portableSpellings (edition : C.Edition) : List String :=
  (C.punctuatorSpellings edition).filter fun spelling =>
    !preprocessingOperatorSpellings.contains spelling

end Silmaril.Formats.Grammar.Cpp.Comparison

end
