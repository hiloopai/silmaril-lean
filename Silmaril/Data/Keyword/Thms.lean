module

public import Silmaril.Data.Keyword.Notation

/-!
# Keyword declaration theorems

The reusable keyword API keeps theorem statements in `Defs` because several
certificates are fields of the canonical support representation.  This header
re-exports the definitions, macro notation, and short exactness theorems for
clients that import `Thms` headers by convention.
-/

@[expose] public section

namespace Silmaril.Data.Keyword

export Support (contains_iff)
export KeywordSet (recognizesString_eq_bytes recognizesByteArray_toUTF8 recognizesBytes_iff
  classifyString_eq_bytes)

end Silmaril.Data.Keyword
