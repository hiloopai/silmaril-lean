module

public import Silmaril.Languages.Rust.Grammar.Rules
public import Silmaril.Languages.Rust.Token.Defs

/-! # Function type parameters in Rust 2024 v1

These rules cover bare named type parameters in the `GenericParams` production
of the Rust Reference pinned in `Source.Defs`. The input follows the grouped
token contract: word leaves supply lexical spellings, and spans come from the
source. Single-character punctuation can have either spacing.
-/

@[expose] public section

namespace Silmaril.Languages.Rust.Grammar

/-- A grouped word interpreted as a type parameter name. The AST span includes
the raw marker when one is written. -/
inductive FnTypeParamIdent : Span → String → Ident → Prop where
  | plain {span : Span} {text : String} :
      rawIdentText text = none → text ≠ "" → text ≠ "_" →
      isRust2024Reserved text = false → FnTypeParamIdent span text ⟨span, text, false⟩
  | raw {span : Span} {spelling text : String} :
      rawIdentText spelling = some text → text ≠ "" → text ≠ "_" →
      isForbiddenRawIdent text = false → FnTypeParamIdent span spelling ⟨span, text, true⟩

/-- The tokens following `<`, through the first closing `>`, and the ordered
AST and unconsumed suffix. `comma` followed by `close` gives a trailing comma. -/
inductive FnTypeParamList : List TokenTree → List Ident → List TokenTree → Prop where
  | close {span : Span} {spacing : Spacing} {rest : List TokenTree} :
      FnTypeParamList (.leaf span (.punct '>' spacing) :: rest) [] rest
  | last {span closeSpan : Span} {spacing : Spacing} {spelling : String} {name : Ident}
      {rest : List TokenTree} :
      FnTypeParamIdent span spelling name →
      FnTypeParamList (.leaf span (.word spelling) :: .leaf closeSpan (.punct '>' spacing) :: rest)
        [name] rest
  | comma {span commaSpan : Span} {spacing : Spacing} {spelling : String} {name : Ident}
      {trees rest : List TokenTree} {names : List Ident} :
      FnTypeParamIdent span spelling name → FnTypeParamList trees names rest →
      FnTypeParamList (.leaf span (.word spelling) :: .leaf commaSpan (.punct ',' spacing) :: trees)
        (name :: names) rest

/-- The optional clause after a function name. Omission consumes zero tokens
and is available only when the next token is not `<`. Distinctness uses the
identifier text, so `T` and `r#T` count as the same parameter name. -/
inductive FnTypeParams : List TokenTree → List Ident → List TokenTree → Prop where
  | omitted {trees : List TokenTree} :
      (∀ span spacing suffix, trees ≠ .leaf span (.punct '<' spacing) :: suffix) →
      FnTypeParams trees [] trees
  | present {span : Span} {spacing : Spacing} {trees rest : List TokenTree} {names : List Ident} :
      FnTypeParamList trees names rest → (names.map Ident.text).Nodup →
      FnTypeParams (.leaf span (.punct '<' spacing) :: trees) names rest

end Silmaril.Languages.Rust.Grammar
