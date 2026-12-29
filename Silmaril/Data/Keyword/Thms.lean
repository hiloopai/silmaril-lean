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

export Support (contains_iff rankNat?_eq_spec keyAt_rank? rankNat?_keyAt rank?_keyAt
  rank?_isSome_eq_contains rankNat?_eq_of_keys_eq)
export KeywordSet (recognizesString_eq_bytes recognizesByteArray_toUTF8 rankString?_eq_bytes
  recognizesBytes_iff recognizesBytes_exact_eq_asciiInsensitive_of_normalized
  classifyString_eq_bytes)
export KeywordMap (toSet_recognizesBytes lookupNormalizedBytes_isSome_eq_contains
  lookupBytes_isSome_eq_recognizesBytes lookupString_eq_bytes)

end Silmaril.Data.Keyword
