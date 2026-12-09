module

public import Silmaril.Formats.Grammar.C.Literal.Defs
public import Silmaril.Formats.Tokenization.Literal.Scanner.Thms

public section

namespace Silmaril.Proofs.Formats.Grammar.C

open Silmaril.Formats.Grammar.C
open Silmaril.Formats.Tokenization.Literal (SparseTrie)
open Silmaril.Formats.Tokenization.Literal.Scanner

private theorem scan_empty (edition : Edition) :
    scanBy classify (SparseTrie.lookup (keywordDictionary edition)) [] = [] := by
  let lookup := SparseTrie.lookup (keywordDictionary edition)
  have lossless := scanBy_lossless classify lookup []
  have nonempty := scanBy_nonempty classify lookup []
  change scanBy classify lookup [] = []
  cases h : scanBy classify lookup [] with
  | nil => rfl
  | cons token rest =>
    rw [h] at lossless nonempty
    simp only [List.flatMap_cons, List.append_eq_nil_iff] at lossless
    exact (nonempty token (List.mem_cons_self ..) lossless.1).elim

theorem scan_keyword_if (edition : Edition) :
    scanString (keywordDictionary edition) "if" = [⟨['i', 'f'], .matched ()⟩] ∧
      scanString (keywordDictionary edition) "if7" = [⟨['i', 'f', '7'], .unknown⟩] := by
  constructor
  · change scanBy classify _ ['i', 'f'] = _
    rw [scanBy_word classify _ 'i' ['f'] (by decide)]
    change _ :: scanBy classify (SparseTrie.lookup (keywordDictionary edition)) [] = _
    rw [scan_empty]
    cases edition <;> decide +kernel
  · change scanBy classify _ ['i', 'f', '7'] = _
    rw [scanBy_word classify _ 'i' ['f', '7'] (by decide)]
    change _ :: scanBy classify (SparseTrie.lookup (keywordDictionary edition)) [] = _
    rw [scan_empty]
    cases edition <;> decide +kernel

end Silmaril.Proofs.Formats.Grammar.C

end
