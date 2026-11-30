module

public import Silmaril.Languages.Rust.Attribute.Defs
import Silmaril.Languages.Rust.Grammar.SimplePath

/-!
# Rust attribute prefix grammar

The [Rust 1.85.0 Reference](https://github.com/rust-lang/reference/blob/b05d56e8dfab65ac842b898ccdac5cd61c163556/src/attributes.md#attributes)
specifies a simple path with optional input and an optional `unsafe(...)`
wrapper. This fragment admits identifiers and `crate`, `self`, and `super` in
paths, with an optional leading `::`. The macro-only `$crate` segment is outside
the source fragment. `::` is a joint punctuation pair, while trivia can
separate `#`, `!`, and `[`.

Inputs are bare, one balanced `()`, `[]`, or `{}` group, or `=` followed by a
nonempty sequence of grouped tokens. Rust's `=` production requires an
expression. This parser retains the entire suffix for a later expression
parser, with no expression, meta-item, or attribute-specific validation.
-/

namespace Silmaril.Languages.Rust.Grammar

private def expectedAttribute (eofByte : Nat) (trees : List TokenTree) (what : String) :
    Diagnostic :=
  ⟨.parse, .expected, trees.head?.elim ⟨eofByte, eofByte⟩ TokenTree.span, none,
    "expected " ++ what⟩

private def trailingAttribute (tree : TokenTree) : Diagnostic :=
  ⟨.parse, .trailingInput, tree.span, none, "trailing input in attribute"⟩

private def attributePath (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (AttributePath × List TokenTree) := do
  let (path, rest) ← parseSimplePathPrefix eofByte trees "attribute path segment"
  let head : AttributePathSegment := ⟨path.head.span, path.head.spelling⟩
  let tail := path.tail.map fun step => (step.separatorSpan, ⟨step.segment.span, step.segment.spelling⟩)
  return (⟨path.span, path.leadingColonColon, head, tail⟩, rest)

private def attributeInput (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic AttributeInput :=
  match trees with
  | [] => .ok .bare
  | [.group delim openSpan closeSpan children] => .ok (.delimited delim openSpan closeSpan children)
  | .group .. :: extra :: _ => .error (trailingAttribute extra)
  | .leaf eqSpan (.punct '=' spacing) :: rest =>
    match spacing, rest with
    | .joint, .leaf nextSpan (.punct '=' _) :: _
    | .joint, .leaf nextSpan (.punct '>' _) :: _ =>
      .error ⟨.parse, .expected, ⟨eqSpan.startByte, nextSpan.endByte⟩, none,
        "expected a single = for attribute input"⟩
    | _, [] => .error (expectedAttribute eofByte [] "tokens after attribute =")
    | _, _ => .ok (.equals eqSpan rest)
  | extra :: _ => .error (trailingAttribute extra)

private def attributeBody (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Option AttributeUnsafe × AttributePath × AttributeInput) := do
  match trees with
  | .leaf keywordSpan (.word "unsafe") :: rest =>
    match rest with
    | [.group .paren openSpan closeSpan children] =>
      let (path, rest) ← attributePath closeSpan.startByte children
      let input ← attributeInput closeSpan.startByte rest
      return (some ⟨keywordSpan, openSpan, closeSpan⟩, path, input)
    | .group .paren .. :: extra :: _ => throw (trailingAttribute extra)
    | _ => throw (expectedAttribute eofByte rest "parentheses after attribute unsafe")
  | _ =>
    let (path, rest) ← attributePath eofByte trees
    let input ← attributeInput eofByte rest
    return (none, path, input)

/-- Parse one `#[...]` or `#![...]` prefix and return its unconsumed sibling
trees. With no initial `#`, return `none`. Once `#` is seen, malformed syntax
produces a diagnostic. The caller supplies the source guarantees of
`TokenStream`, an EOF byte offset for this list, and the placement policy. -/
public def parseAttributePrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Option (Attribute × List TokenTree)) := do
  match trees with
  | .leaf hashSpan (.punct '#' _) :: rest =>
    let (style, rest) : AttributeStyle × List TokenTree := match rest with
      | .leaf bangSpan (.punct '!' _) :: rest => (.inner bangSpan, rest)
      | _ => (.outer, rest)
    match rest with
    | .group .bracket openSpan closeSpan children :: rest =>
      let (unsafeWrapper, path, input) ← attributeBody closeSpan.startByte children
      return some (⟨⟨hashSpan.startByte, closeSpan.endByte⟩, hashSpan, style, openSpan, closeSpan,
        unsafeWrapper, path, input⟩, rest)
    | _ => throw (expectedAttribute eofByte rest "attribute brackets")
  | _ => return none

end Silmaril.Languages.Rust.Grammar
