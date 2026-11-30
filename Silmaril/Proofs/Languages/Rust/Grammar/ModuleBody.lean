module

public import Silmaril.Languages.Rust.Grammar.ModuleBody.Defs

public section

namespace Silmaril.Proofs.Languages.Rust.Grammar

open Silmaril.Languages.Rust
open Silmaril.Languages.Rust.Grammar

theorem parseModuleBodyPrefix_iff {α : Type} {eofByte : Nat}
    {parseContents : Nat → List TokenTree → Except Diagnostic (List Attribute × List (Decorated α))}
    {Contents : Nat → List TokenTree → List Attribute → List (Decorated α) → Prop}
    {trees rest : List TokenTree} {body : ModuleBody α}
    (hContents : ∀ eof children attrs items,
      parseContents eof children = .ok (attrs, items) ↔ Contents eof children attrs items) :
    parseModuleBodyPrefix eofByte parseContents trees = .ok (body, rest) ↔
      ModuleBodyPrefix Contents trees body rest := by
  constructor
  · intro h
    unfold parseModuleBodyPrefix at h
    split at h
    · cases h
      exact .declaration
    · rename_i openSpan closeSpan children suffix
      cases hBody : parseContents closeSpan.startByte children with
      | error e => simp [hBody, bind, Except.bind] at h
      | ok parsed =>
        obtain ⟨attrs, items⟩ := parsed
        simp [hBody, bind, Except.bind] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inline ((hContents _ _ _ _).mp hBody)
    · contradiction
  · intro h
    cases h with
    | declaration => rfl
    | inline hBody =>
      simp [parseModuleBodyPrefix, (hContents _ _ _ _).mpr hBody, bind, Except.bind]
      rfl

end Silmaril.Proofs.Languages.Rust.Grammar
