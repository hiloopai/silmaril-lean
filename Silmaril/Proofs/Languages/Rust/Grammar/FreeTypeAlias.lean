module

public import Silmaril.Languages.Rust.Grammar.FreeTypeAlias.Defs
import all Silmaril.Languages.Rust.Grammar.FreeTypeAlias.Defs

namespace Silmaril.Languages.Rust.Grammar

public theorem Proofs.parseFreeTypeAliasTail_iff {eof : Nat} {keyword : Span} {trees rest : List TokenTree}
    {item : FreeTypeAlias} :
    parseFreeTypeAliasTail eof keyword trees = .ok (item, rest) ↔ FreeTypeAliasTail eof keyword trees item rest := by
  constructor
  · intro h
    unfold parseFreeTypeAliasTail at h
    cases hn : parseIdentPrefix eof trees with
    | error => simp [hn, bind, Except.bind] at h
    | ok n =>
      rcases n with ⟨name, afterName⟩
      simp only [hn, bind, Except.bind, pure, Except.pure] at h
      split at h <;> try contradiction
      rename_i eq eqSpace afterEq
      cases ht : parseTyPrefix eof afterEq with
      | error => simp [ht] at h
      | ok t =>
        rcases t with ⟨ty, afterTy⟩
        simp only [ht] at h
        split at h <;> try contradiction
        rename_i semi semiSpace suffix
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact .alias hn ht
  · intro h
    cases h with
    | alias hn ht => simp [parseFreeTypeAliasTail, hn, ht, bind, Except.bind, pure, Except.pure]

end Silmaril.Languages.Rust.Grammar
