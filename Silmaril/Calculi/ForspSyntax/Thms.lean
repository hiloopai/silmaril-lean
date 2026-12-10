module

public import Silmaril.Calculi.ForspSyntax.Reader
import Silmaril.Proofs.Calculi.ForspSyntax.Reader

/-! # Forsp reader and lowering theorems -/

public section

namespace Silmaril.Calculi.ForspSyntax

/-- Characterize *all* successful token parses, without a bound on nesting depth. -/
theorem parseTokens_iff (ts : List Token) (xs : Forms) :
    parseTokens ts = .ok xs ↔ xs.tokens = ts :=
  ⟨Proofs.tokens_of_parseTokens ts xs, fun h => h ▸ Proofs.parseTokens_tokens xs⟩

theorem lex_renderTokens (r : Reader) (ts : List Token) (h : ∀ t ∈ ts, t.Printable r) :
    lex r (renderTokens ts) = .ok ts :=
  Proofs.lex_renderTokens r ts h

/-- Exact text round trip, before macro expansion or number recognition. -/
theorem parse_render (r : Reader) (xs : Forms) (h : xs.Printable r) :
    parse r xs.render = .ok xs := by
  rw [parse, Forms.render, lex_renderTokens r xs.tokens h]
  exact Proofs.parseTokens_tokens xs

end Silmaril.Calculi.ForspSyntax
