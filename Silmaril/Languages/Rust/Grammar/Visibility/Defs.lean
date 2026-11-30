module

public import Silmaril.Languages.Rust.Syntax.Items

/-! # Optional item visibility in grouped Rust tokens

The supported productions are bare `pub` and the three shorthand restrictions
`pub(crate)`, `pub(self)`, and `pub(super)`, from the pinned
[Rust Reference](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/visibility-and-privacy.md#visibility-and-privacy).
Visibility here records written syntax. Scope and privacy checks belong to
later stages.
-/

@[expose] public section

namespace Silmaril.Languages.Rust.Grammar

/-- Declarative optional visibility with the exact remaining sibling trees.
The negative premises distinguish absence from bare `pub` and distinguish
bare `pub` from a restriction, including a malformed restriction. -/
inductive VisibilityPrefix : List TokenTree → Option Visibility → List TokenTree → Prop where
  | omitted {trees : List TokenTree}
      (noPub : ∀ span rest, trees ≠ .leaf span (.word "pub") :: rest) :
      VisibilityPrefix trees none trees
  | bare {pubSpan : Span} {rest : List TokenTree}
      (noRestriction : ∀ openSpan closeSpan children suffix,
        rest ≠ .group .paren openSpan closeSpan children :: suffix) :
      VisibilityPrefix (.leaf pubSpan (.word "pub") :: rest) (some (.pub pubSpan)) rest
  | crate {pubSpan openSpan scopeSpan closeSpan : Span} {rest : List TokenTree} :
      VisibilityPrefix
        (.leaf pubSpan (.word "pub") ::
          .group .paren openSpan closeSpan [.leaf scopeSpan (.word "crate")] :: rest)
        (some (.restricted pubSpan openSpan .crate scopeSpan closeSpan)) rest
  | self {pubSpan openSpan scopeSpan closeSpan : Span} {rest : List TokenTree} :
      VisibilityPrefix
        (.leaf pubSpan (.word "pub") ::
          .group .paren openSpan closeSpan [.leaf scopeSpan (.word "self")] :: rest)
        (some (.restricted pubSpan openSpan .self scopeSpan closeSpan)) rest
  | super {pubSpan openSpan scopeSpan closeSpan : Span} {rest : List TokenTree} :
      VisibilityPrefix
        (.leaf pubSpan (.word "pub") ::
          .group .paren openSpan closeSpan [.leaf scopeSpan (.word "super")] :: rest)
        (some (.restricted pubSpan openSpan .super scopeSpan closeSpan)) rest

/-- Parse optional visibility, leaving the following sibling trees untouched.
A parenthesis group immediately after `pub` commits to a restriction. The
caller supplies the lexical and span guarantees of `TokenStream`. -/
def parseVisibilityPrefix (trees : List TokenTree) :
    Except Diagnostic (Option Visibility × List TokenTree) :=
  match trees with
  | .leaf pubSpan (.word "pub") :: .group .paren openSpan closeSpan children :: rest =>
    match children with
    | [.leaf scopeSpan (.word "crate")] =>
      .ok (some (.restricted pubSpan openSpan .crate scopeSpan closeSpan), rest)
    | [.leaf scopeSpan (.word "self")] =>
      .ok (some (.restricted pubSpan openSpan .self scopeSpan closeSpan), rest)
    | [.leaf scopeSpan (.word "super")] =>
      .ok (some (.restricted pubSpan openSpan .super scopeSpan closeSpan), rest)
    | _ =>
      .error ⟨.parse, .expected, children.head?.elim
        ⟨closeSpan.startByte, closeSpan.startByte⟩ TokenTree.span, none,
        "expected crate, self, or super as the visibility restriction"⟩
  | .leaf pubSpan (.word "pub") :: rest => .ok (some (.pub pubSpan), rest)
  | _ => .ok (none, trees)

end Silmaril.Languages.Rust.Grammar
