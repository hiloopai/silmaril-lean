module

import Silmaril.Formats.Grammar.C.Word.Thms

namespace Silmaril.Formats.Grammar.C.Word

open Tokenization.Literal (utf8)

example (edition : Edition) :
    observe edition (utf8 "if(") = some ⟨⟨utf8 "if", .keyword⟩, 2, utf8 "("⟩ ∧
    observe edition (utf8 "if7(") = some ⟨⟨utf8 "if7", .identifier⟩, 3, utf8 "("⟩ := by
  cases edition <;> decide +kernel

example :
    observe .c99 (utf8 "_Thread_local;") =
      some ⟨⟨utf8 "_Thread_local", .identifier⟩, 13, utf8 ";"⟩ ∧
    observe .c11 (utf8 "_Thread_local;") =
      some ⟨⟨utf8 "_Thread_local", .keyword⟩, 13, utf8 ";"⟩ ∧
    observe .c17 (utf8 "_Thread_local;") =
      some ⟨⟨utf8 "_Thread_local", .keyword⟩, 13, utf8 ";"⟩ := by decide +kernel

example :
    observe .c11 (utf8 "IF_7") = some ⟨⟨utf8 "IF_7", .identifier⟩, 4, []⟩ ∧
    observe .c11 (utf8 "7if") = none ∧ observe .c11 (utf8 " if") = none ∧
    observe .c11 [] = none := by decide +kernel

-- The ASCII profile leaves the UTF-8 bytes and UCN spelling in the suffix.
example :
    observe .c11 (utf8 "ifé") = some ⟨⟨utf8 "if", .keyword⟩, 2, utf8 "é"⟩ ∧
    observe .c11 (utf8 "if\\u00e9") = some ⟨⟨utf8 "if", .keyword⟩, 2, utf8 "\\u00e9"⟩ ∧
    observe .c11 (utf8 "éif") = none ∧ observe .c11 (utf8 "\\u00e9if") = none := by decide +kernel

end Silmaril.Formats.Grammar.C.Word
