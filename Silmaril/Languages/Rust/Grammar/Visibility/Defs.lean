module

public import Silmaril.Languages.Rust.Syntax.Items
import Silmaril.Languages.Rust.Grammar.Rules
import Silmaril.Languages.Rust.Grammar.SimplePath

/-! # Optional item visibility in grouped Rust tokens

The productions are bare `pub`, the three shorthand restrictions and
`pub(in SimplePath)`, from the pinned
[Rust Reference](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/visibility-and-privacy.md#visibility-and-privacy).
The Edition 2024 rule requires `crate`, `self` or `super` as the first
segment. Visibility records written syntax. Placement, resolution and privacy
checks belong to later stages.
-/

namespace Silmaril.Languages.Rust.Grammar

/-- The Edition 2024 leading keywords for an explicit visibility path. -/
@[expose] public def isVisibilityPathRoot (spelling : String) : Bool :=
  ["crate", "self", "super"].contains spelling

/-- A path segment word under the grouped source-token contract. -/
public def IsVisibilityPathSegment (spelling : String) : Prop :=
  match rawIdentText spelling with
  | some text => text ≠ "" ∧ text ≠ "_" ∧ isForbiddenRawIdent text = false
  | none => isVisibilityPathRoot spelling ∨
    (spelling ≠ "" ∧ spelling ≠ "_" ∧ isRust2024Reserved spelling = false)

@[expose] public section

/-- The entire sequence of joint separators and segment words after the root. -/
inductive VisibilityPathTail : List TokenTree → List SimplePathStep → Prop where
  | nil : VisibilityPathTail [] []
  | step {left right segmentSpan : Span} {spacing : Spacing} {spelling : String}
      {trees : List TokenTree} {steps : List SimplePathStep}
      (segment : IsVisibilityPathSegment spelling) (tail : VisibilityPathTail trees steps) :
      VisibilityPathTail
        (.leaf left (.punct ':' .joint) :: .leaf right (.punct ':' spacing) ::
          .leaf segmentSpan (.word spelling) :: trees)
        (⟨⟨left.startByte, right.endByte⟩, ⟨segmentSpan, spelling⟩⟩ :: steps)

/-- An Edition 2024 visibility path consuming all trees after `in`. -/
inductive VisibilityPath : List TokenTree → SimplePath → Prop where
  | path {headSpan : Span} {spelling : String}
      {trees : List TokenTree} {steps : List SimplePathStep}
      (root : isVisibilityPathRoot spelling) (tail : VisibilityPathTail trees steps) :
      VisibilityPath (.leaf headSpan (.word spelling) :: trees)
        ⟨⟨headSpan.startByte,
          steps.getLast?.elim headSpan.endByte (fun step => step.segment.span.endByte)⟩,
          none, ⟨headSpan, spelling⟩, steps⟩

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
  | restrictedIn {pubSpan openSpan inSpan closeSpan : Span} {children rest : List TokenTree}
      {path : SimplePath} (writtenPath : VisibilityPath children path) :
      VisibilityPrefix
        (.leaf pubSpan (.word "pub") ::
          .group .paren openSpan closeSpan (.leaf inSpan (.word "in") :: children) :: rest)
        (some (.restrictedIn pubSpan openSpan inSpan path closeSpan)) rest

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
    | .leaf inSpan (.word "in") :: pathTrees => do
      let path ← parsePath closeSpan pathTrees
      return (some (.restrictedIn pubSpan openSpan inSpan path closeSpan), rest)
    | _ =>
      .error ⟨.parse, .expected, children.head?.elim
        ⟨closeSpan.startByte, closeSpan.startByte⟩ TokenTree.span, none,
        "expected crate, self, super, or in as the visibility restriction"⟩
  | .leaf pubSpan (.word "pub") :: rest => .ok (some (.pub pubSpan), rest)
  | _ => .ok (none, trees)
where
  parsePath (closeSpan : Span) (trees : List TokenTree) : Except Diagnostic SimplePath := do
    let rootError : Diagnostic := ⟨.parse, .expected,
      trees.head?.elim ⟨closeSpan.startByte, closeSpan.startByte⟩ TokenTree.span, none,
      "expected a visibility path starting with crate, self, or super"⟩
    let .leaf _ (.word spelling) :: _ := trees | throw rootError
    if !isVisibilityPathRoot spelling then throw rootError
    let (path, rest) ← parseSimplePathPrefix closeSpan.startByte trees "visibility path segment"
    match rest with
    | [] => .ok path
    | tree :: _ =>
      .error ⟨.parse, .expected, tree.span, none, "expected end of visibility restriction"⟩

end

end Silmaril.Languages.Rust.Grammar
