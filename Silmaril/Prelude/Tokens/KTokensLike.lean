module

public import Silmaril.Prelude.Tokens.Like
public import Silmaril.Prelude.Tokens.Thms

/-! # `TokenListLike` instance for `KTokens`

Registers `KTokens τ` as a `TokenListLike` with token type `τ` and projection `KTokens.toList`.
This lets `Silmaril.Formats.Tokenization.TokenListLike` and other generic combinators accept
`KTokens` directly, without wrapping or conversion. -/

@[expose] public section

namespace Silmaril

universe u

/-- `KTokens τ` projects to its tokens via `KTokens.toList`. -/
instance {τ : Type u} : TokenListLike (KTokens τ) τ where
  toTokenList := KTokens.toList

end Silmaril
