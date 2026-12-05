module

public import Silmaril.Languages.Rust.Grammar.Supertrait.Defs
import all Silmaril.Languages.Rust.Grammar.Supertrait.Defs
import Silmaril.Languages.Rust.Grammar.AssociatedItem.Thms

namespace Silmaril.Languages.Rust.Grammar

public theorem Proofs.parseSupertraitPrefix_iff {eof : Nat} {trees rest : List TokenTree}
    {item : Decorated SupertraitItem} :
    parseSupertraitPrefix eof trees = .ok (item, rest) ↔ SupertraitPrefix eof trees item rest := by
  constructor
  · intro h
    unfold parseSupertraitPrefix at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases hd : parseItemDecorationPrefix eof trees with
    | error => simp [hd] at h
    | ok d =>
      rcases d with ⟨dec, input⟩
      simp only [hd] at h
      split at h <;> try contradiction
      rename_i keyword tail
      cases hi : parseIdentPrefix eof tail with
      | error => simp [hi] at h
      | ok v =>
        rcases v with ⟨name, afterName⟩
        cases hg : parseGenericParamsPrefix eof afterName with
        | error => simp [hi, hg] at h
        | ok v =>
          rcases v with ⟨params, afterParams⟩
          cases hb : parseTypeBoundsPrefix eof supertraitEnd afterParams with
          | error => simp [hi, hg, hb] at h
          | ok v =>
            rcases v with ⟨bounds, afterBounds⟩
            cases hw : parseWhereClausePrefix eof afterBounds with
            | error => simp [hi, hg, hb, hw] at h
            | ok v =>
              rcases v with ⟨clause, afterWhere⟩
              cases hm : parseOrderedAssociatedBodyPrefix .traitDecl eof afterWhere with
              | error => simp [hi, hg, hb, hw, hm] at h
              | ok v =>
                rcases v with ⟨body, suffix⟩
                simp [hi, hg, hb, hw, hm] at h
                rcases h with ⟨rfl, rfl⟩
                exact .item hd hi hg hb hw (parseOrderedAssociatedBodyPrefix_iff.mp hm)
  · intro h
    cases h with
    | item hd hi hg hb hw hm =>
      simp [parseSupertraitPrefix, hd, hi, hg, hb, hw, parseOrderedAssociatedBodyPrefix_iff.mpr hm,
        bind, Except.bind, pure, Except.pure]

public theorem Proofs.parseSupertraitTrees_iff {eof : Nat} {trees : List TokenTree} {item : Decorated SupertraitItem} :
    parseSupertraitTrees eof trees = .ok item ↔ SupertraitPrefix eof trees item [] := by
  rw [← Proofs.parseSupertraitPrefix_iff]
  cases h : parseSupertraitPrefix eof trees with
  | error => simp [parseSupertraitTrees, h, bind, Except.bind]
  | ok v =>
    rcases v with ⟨parsed, rest⟩
    cases rest <;> simp [parseSupertraitTrees, h, bind, Except.bind, pure, Except.pure]

end Silmaril.Languages.Rust.Grammar
