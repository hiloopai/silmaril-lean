module

public import Silmaril.Formats.Grammar.C.Defs
public import Silmaril.Formats.Tokenization.Literal.Defs

@[expose] public section

namespace Silmaril.Formats.Grammar.C

open Silmaril.Formats.Tokenization.Literal (CharTrie)

/-- Exact keyword keys for the existing literal scanner. The scanner's word
classifier groups digits, underscores and non-ASCII scalars with letters.
That grouping is a reference profile for this dictionary. C preprocessing
tokens, universal character names, literals and comments require C-specific
recognition. -/
def keywordDictionary (edition : Edition) : CharTrie Unit :=
  CharTrie.ofEntries ((keywords edition).map fun spelling => (spelling, ()))

end Silmaril.Formats.Grammar.C

end
