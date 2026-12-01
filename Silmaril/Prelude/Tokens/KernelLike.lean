module

public import Silmaril.Prelude.Tokens.Thms
public import Silmaril.Prelude.Tokens.Like

/-! # Kernel tokens as a token-list projection

A direct `TokenListLike` instance for `KTokens`. The projection is the canonical
left-to-right token order of the left-packed sequence, so it reuses the existing
`Seq` value-order laws (`KTokens.toList_ofList`, `KTokens.toList_append`) rather
than introducing a second ordering. `KTokens` is a storage pivot; this instance
exposes its leaf order without identifying the pivot with a leaf-syntax tree. -/

@[expose] public section

namespace Silmaril

universe u
variable {τ : Type u}

/-- Project a kernel-token sequence to its tokens in left-to-right order. -/
instance : TokenListLike (KTokens τ) τ where
  toTokenList := KTokens.toList

@[simp] theorem KTokens.toTokenList_eq (tokens : KTokens τ) :
    TokenListLike.toTokenList tokens = tokens.toList := rfl

/-- The projection recovers exactly the inserted values, in order. -/
@[simp] theorem KTokens.toTokenList_ofList (items : List τ) :
    TokenListLike.toTokenList (KTokens.ofList items) = items :=
  KTokens.toList_ofList items

/-- Projection commutes with the sequence append, preserving value order across the join. -/
@[simp] theorem KTokens.toTokenList_append (left right : KTokens τ) :
    TokenListLike.toTokenList (left ++ right) =
      TokenListLike.toTokenList left ++ TokenListLike.toTokenList right :=
  KTokens.toList_append left right

end Silmaril
