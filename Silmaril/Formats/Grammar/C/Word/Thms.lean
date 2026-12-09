module

public import Silmaril.Formats.Grammar.C.Word.Defs
import Silmaril.Proofs.Formats.Grammar.C.Word.Basic

public section

namespace Silmaril.Formats.Grammar.C.Word

open Alphabet (cIdentifierContinue)

theorem classify_keyword_iff (edition : Edition) (spelling : Tokenization.Bytes) :
    classify edition spelling = .keyword ↔ IsKeyword edition spelling :=
  Proofs.Formats.Grammar.C.Word.classify_keyword_iff edition spelling

theorem classify_identifier_iff (edition : Edition) (spelling : Tokenization.Bytes) :
    classify edition spelling = .identifier ↔ ¬ IsKeyword edition spelling :=
  Proofs.Formats.Grammar.C.Word.classify_identifier_iff edition spelling

theorem parseSpelling_eq_some_iff {input spelling rest : Tokenization.Bytes} :
    parseSpelling input = some (spelling, rest) ↔
      input = spelling ++ rest ∧ IsSpelling spelling ∧ (cIdentifierContinue none true).Stops rest :=
  Proofs.Formats.Grammar.C.Word.parseSpelling_eq_some_iff

theorem parse_models (edition : Edition) : Prefix.Models (parse edition) (Matches edition) :=
  Proofs.Formats.Grammar.C.Word.parse_models edition

theorem observe_iff (edition : Edition) (input : Tokenization.Bytes)
    (result : Prefix.Observation Token) :
    observe edition input = some result ↔
      Matches edition input result.value result.rest ∧ result.stop = result.value.spelling.length :=
  Proofs.Formats.Grammar.C.Word.observe_iff edition input result

/-- A spelling outside the C11 keyword additions yields the same successful
observation in C99 and C11. The hypothesis only concerns the consumed word. -/
theorem observe_c99_iff_c11 (input : Tokenization.Bytes) (result : Prefix.Observation Token)
    (h : IsKeyword .c11 result.value.spelling → IsKeyword .c99 result.value.spelling) :
    observe .c99 input = some result ↔ observe .c11 input = some result :=
  Proofs.Formats.Grammar.C.Word.observe_c99_iff_c11 input result h

/-- C11 and C17 have identical keyword inventories and word observations. -/
theorem observe_c11_eq_c17 : observe .c11 = observe .c17 := rfl

end Silmaril.Formats.Grammar.C.Word
