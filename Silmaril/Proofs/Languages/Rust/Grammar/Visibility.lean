module

public import Silmaril.Languages.Rust.Grammar.Visibility.Defs

public section

namespace Silmaril.Proofs.Languages.Rust.Grammar

open Silmaril.Languages.Rust
open Silmaril.Languages.Rust.Grammar

theorem parseVisibilityPrefix_sound {trees rest : List TokenTree} {visibility : Option Visibility}
    (h : parseVisibilityPrefix trees = .ok (visibility, rest)) :
    VisibilityPrefix trees visibility rest := by
  unfold parseVisibilityPrefix at h
  split at h
  · split at h
    · cases h
      exact .crate
    · cases h
      exact .self
    · cases h
      exact .super
    · contradiction
  · rename_i pubSpan rest notParen
    cases h
    refine .bare ?_
    intro op cl children suffix eq
    subst rest
    exact notParen _ _ _ _ rfl
  · rename_i trees notRestricted notPub
    cases h
    exact .omitted notPub

theorem parseVisibilityPrefix_complete {trees rest : List TokenTree} {visibility : Option Visibility}
    (h : VisibilityPrefix trees visibility rest) :
    parseVisibilityPrefix trees = .ok (visibility, rest) := by
  cases h with
  | omitted noPub =>
    unfold parseVisibilityPrefix
    split
    · exact (noPub _ _ rfl).elim
    · exact (noPub _ _ rfl).elim
    · rfl
  | bare noRestriction =>
    unfold parseVisibilityPrefix
    split
    · rename_i eq
      exact (noRestriction _ _ _ _ (List.cons.inj eq).2).elim
    · rename_i eq
      cases eq
      rfl
    · rename_i noPub
      exact (noPub _ _ rfl).elim
  | crate => rfl
  | self => rfl
  | super => rfl

end Silmaril.Proofs.Languages.Rust.Grammar
