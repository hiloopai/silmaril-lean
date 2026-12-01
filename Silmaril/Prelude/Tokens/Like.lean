module

public import Init.Data.Array.Basic

@[expose] public section

namespace Silmaril

universe u v

/-- A representation with a designated token alphabet and an ordered list projection. -/
class TokenListLike (Seq : Type u) (Token : outParam (Type v)) where
  /-- Project a representation to its tokens in sequence order, first token at the head. -/
  toTokenList : Seq → List Token

instance {Token : Type u} : TokenListLike (List Token) Token where
  toTokenList := id

instance {Token : Type u} : TokenListLike (Array Token) Token where
  toTokenList := Array.toList

end Silmaril
