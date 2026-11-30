module

public import Silmaril.Languages.Rust.Attribute.Defs
import Silmaril.Languages.Rust.Grammar.Rules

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

private def isPathSegment (spelling : String) : Bool :=
  match rawIdentText spelling with
  | some text => !text.isEmpty && text != "_" && !isForbiddenRawIdent text
  | none => ["crate", "self", "super"].contains spelling ||
      (!spelling.isEmpty && spelling != "_" && !isRust2024Reserved spelling)

private def pathSegment (tree : TokenTree) : Except Diagnostic AttributePathSegment := do
  if let .leaf span (.word spelling) := tree then
    if isPathSegment spelling then return ⟨span, spelling⟩
  throw ⟨.parse, .expected, tree.span, none, "expected attribute path segment"⟩

private def pathTail (eofByte : Nat) : List TokenTree →
    Except Diagnostic (List (Span × AttributePathSegment) × List TokenTree)
  | .leaf left (.punct ':' .joint) :: .leaf right (.punct ':' _) :: rest => do
    match rest with
    | tree :: suffix =>
      let segment ← pathSegment tree
      let (tail, rest) ← pathTail eofByte suffix
      return ((⟨left.startByte, right.endByte⟩, segment) :: tail, rest)
    | [] => throw (expectedAttribute eofByte [] "attribute path segment")
  | rest => .ok ([], rest)

private def attributePath (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (AttributePath × List TokenTree) := do
  let (leading, rest) := match trees with
    | .leaf left (.punct ':' .joint) :: .leaf right (.punct ':' _) :: rest =>
      (some (⟨left.startByte, right.endByte⟩ : Span), rest)
    | _ => (none, trees)
  let tree :: rest := rest | throw (expectedAttribute eofByte [] "attribute path segment")
  let head ← pathSegment tree
  let (tail, rest) ← pathTail eofByte rest
  let startByte := leading.elim head.span.startByte Span.startByte
  let endByte := tail.getLast?.elim head.span.endByte (fun (_, last) => last.span.endByte)
  return (⟨⟨startByte, endByte⟩, leading, head, tail⟩, rest)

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
