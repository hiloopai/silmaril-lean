module

public import Silmaril.Formats.Grammar.C.Literal.Defs
public import Silmaril.Formats.Tokenization.Literal.Scanner.Thms
import Silmaril.Formats.Tokenization.Literal.Thms
import Silmaril.Proofs.Formats.Grammar.C.Literal

@[expose] public section

namespace Silmaril.Formats.Grammar.C

open Silmaril.Formats.Tokenization.Literal (CharTrie)
open Silmaril.Formats.Tokenization.Literal.Scanner

theorem keywordDictionary_lookup_isSome_iff (edition : Edition) (spelling : String) :
    ((keywordDictionary edition).lookup spelling).isSome ↔ spelling ∈ keywords edition := by
  rw [keywordDictionary, CharTrie.lookup_ofEntries, List.lookup_isSome_iff]
  simp

/-- The literal scanner tests the entire word against the selected edition's
keyword inventory. -/
theorem scan_keyword_if (edition : Edition) :
    scanString (keywordDictionary edition) "if" = [⟨['i', 'f'], .matched ()⟩] ∧
      scanString (keywordDictionary edition) "if7" = [⟨['i', 'f', '7'], .unknown⟩] :=
  Proofs.Formats.Grammar.C.scan_keyword_if edition

end Silmaril.Formats.Grammar.C

end
