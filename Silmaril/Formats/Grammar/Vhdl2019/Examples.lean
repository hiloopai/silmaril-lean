module

import Silmaril.Formats.Grammar.C.Thms
import Silmaril.Formats.Grammar.Vhdl2019.Thms

namespace Silmaril.Formats.Grammar.Vhdl2019

/-- Shared spellings with C11 punctuators in VHDL inventory order.
VHDL uses the shared spelling `<<` in external names (§8.7). -/
example :
    ((delimiterSpellings .single ++ delimiterSpellings .compound).filter
      (C.punctuatorSpellings .c11).contains) =
      ["&", "(", ")", "*", "+", ",", "-", ".", "/", ":", ";", "<", "=", ">", "|", "[", "]", "?",
       "/=", ">=", "<=", "<<", ">>"] := by decide +kernel

example :
    classifyDelimiter? "?<=" = some .compound ∧
      C.canonicalPunctuator? .c11 "?<=" = none ∧
      classifyDelimiter? "!=" = none ∧
      C.canonicalPunctuator? .c11 "!=" = some "!=" ∧
      classifyDelimiter? "<:" = none ∧
      C.canonicalPunctuator? .c11 "<:" = some "[" := by decide +kernel

-- A compound spelling can have listed proper prefixes. Lookup never splits the input.
example :
    classifyDelimiter? "?" = some .single ∧
      classifyDelimiter? "?<" = some .compound ∧
      classifyDelimiter? "? <=" = none ∧
      classifyDelimiter? "[]" = none := by decide +kernel

-- The complete source forms below need lexical rules beyond delimiter lookup.
example :
    classifyDelimiter? "-" = some .single ∧ classifyDelimiter? "--" = none ∧
      C.canonicalPunctuator? .c11 "--" = some "--" ∧
      classifyDelimiter? "/*" = none ∧
      classifyDelimiter? "'" = some .single ∧ classifyDelimiter? "'0'" = none ∧
      classifyDelimiter? "`" = some .single ∧ classifyDelimiter? "`protect" = none ∧
      classifyDelimiter? "16#FF#" = none ∧ classifyDelimiter? "X\"FF\"" = none := by decide +kernel

example :
    "<=" ∈ symbolicOperatorSpellings ∧
      classifyDelimiter? ":=" = some .compound ∧ ":=" ∉ symbolicOperatorSpellings ∧
      classifyDelimiter? "and" = none ∧ "and" ∉ symbolicOperatorSpellings := by decide +kernel

end Silmaril.Formats.Grammar.Vhdl2019
