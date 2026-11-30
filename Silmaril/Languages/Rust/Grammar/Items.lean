module

public import Silmaril.Languages.Rust.Grammar.Visibility.Defs
import Silmaril.Languages.Rust.Grammar.Defs
import Silmaril.Languages.Rust.Grammar.ItemSequence

/-! # General file items over grouped Rust tokens

See [the general items contract](../../../../docs/projects/rust-general-items.md)
for the admitted source forms. Prefix entry points use the source guarantees of
`TokenStream` and preserve the unconsumed sibling trees.
-/

namespace Silmaril.Languages.Rust.Grammar

private def expectedItemSyntax (eofByte : Nat) (trees : List TokenTree) (what : String) :
    Diagnostic :=
  ⟨.parse, .expected, trees.head?.elim ⟨eofByte, eofByte⟩ TokenTree.span, none,
    "expected " ++ what⟩

private def decorate (outerAttrs : List Attribute) (trees : List TokenTree) :
    Except Diagnostic (ItemDecoration × List TokenTree) := do
  let (visibility, rest) ← parseVisibilityPrefix trees
  return (⟨outerAttrs, visibility⟩, rest)

/-- Parse outer attributes followed by optional visibility. Useful before
additional item productions or in declaration positions such as struct fields.
`eofByte` is the end of the sibling list's source region. -/
public def parseItemDecorationPrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (ItemDecoration × List TokenTree) := do
  let (attrs, rest) ← ItemSequence.parseOuterAttrs eofByte trees
  decorate attrs rest

private def parseField (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Decorated StructField × List TokenTree) := do
  let (decoration, rest) ← parseItemDecorationPrefix eofByte trees
  let (name, rest) ← parseIdentPrefix eofByte rest
  let .leaf colonSpan (.punct ':' _) :: afterColon := rest
    | throw (expectedItemSyntax eofByte rest ":")
  let (ty, rest) ← parseTyPrefix eofByte afterColon
  let declarationSpan : Span := ⟨name.span.startByte, ty.span.endByte⟩
  match rest with
  | [] => return (⟨decoration, ⟨declarationSpan, name, colonSpan, ty, none⟩⟩, [])
  | .leaf commaSpan (.punct ',' _) :: rest =>
    return (⟨decoration, ⟨declarationSpan, name, colonSpan, ty, some commaSpan⟩⟩, rest)
  | _ => throw (expectedItemSyntax eofByte rest ", or end of struct fields")

private def parseFields (eofByte : Nat) :
    Nat → List TokenTree → List (Decorated StructField) →
      Except Diagnostic (List (Decorated StructField))
  | _, [], fieldsRev => .ok fieldsRev.reverse
  | 0, trees, _ => .error ⟨.parse, .unsupported,
      trees.head?.elim ⟨eofByte, eofByte⟩ TokenTree.span, none, "parser recursion budget exhausted"⟩
  | fuel + 1, trees, fieldsRev => do
    let (field, rest) ← parseField eofByte trees
    parseFields eofByte fuel rest (field :: fieldsRev)

private def parseStruct (eofByte : Nat) (keywordSpan : Span) (trees : List TokenTree) :
    Except Diagnostic (StructItem × List TokenTree) := do
  let (name, rest) ← parseIdentPrefix eofByte trees
  match rest with
  | .group .brace openSpan closeSpan children :: rest =>
    let fields ← parseFields closeSpan.startByte children.length children []
    return (⟨⟨keywordSpan.startByte, closeSpan.endByte⟩, keywordSpan, name,
      .named openSpan closeSpan fields⟩, rest)
  | .leaf semiSpan (.punct ';' _) :: rest =>
    return (⟨⟨keywordSpan.startByte, semiSpan.endByte⟩, keywordSpan, name, .unit semiSpan⟩, rest)
  | _ => throw (expectedItemSyntax eofByte rest "struct field braces or ;")

private def parseUseAlias (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Option UseAlias × List TokenTree) := do
  match trees with
  | .leaf asSpan (.word "as") :: .leaf span (.word "_") :: rest =>
    return (some ⟨asSpan, .underscore span⟩, rest)
  | .leaf asSpan (.word "as") :: rest =>
    let (name, rest) ← parseIdentPrefix eofByte rest
    return (some ⟨asSpan, .ident name⟩, rest)
  | _ => return (none, trees)

private def parseUse (eofByte : Nat) (keywordSpan : Span) (trees : List TokenTree) :
    Except Diagnostic (UseItem × List TokenTree) := do
  let (path, rest) ← parseSimplePathPrefix eofByte trees "import path segment"
  let (alias, rest) ← parseUseAlias eofByte rest
  let .leaf semiSpan (.punct ';' _) :: rest := rest
    | throw (expectedItemSyntax eofByte rest ";")
  return (⟨⟨keywordSpan.startByte, semiSpan.endByte⟩, keywordSpan, path, alias, semiSpan⟩, rest)

private def parseItemBody (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Item × List TokenTree) :=
  match trees with
  | .leaf _ (.word "fn") :: _ =>
    (parseFnPrefix eofByte trees).map fun (item, rest) => (.fnItem item, rest)
  | .leaf span (.word "struct") :: rest =>
    (parseStruct eofByte span rest).map fun (item, rest) => (.structItem item, rest)
  | .leaf span (.word "use") :: rest =>
    (parseUse eofByte span rest).map fun (item, rest) => (.useItem item, rest)
  | _ => .error (expectedItemSyntax eofByte trees "fn, struct, or use item")

/-- Parse one file item with outer attributes and optional visibility. The
suffix starts at the first sibling after the item. Inner attributes belong
to the surrounding file parser. -/
public def parseItemPrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Decorated Item × List TokenTree) := do
  let (decoration, rest) ← parseItemDecorationPrefix eofByte trees
  let (item, rest) ← parseItemBody eofByte rest
  return (⟨decoration, item⟩, rest)

/-- Parse all file items and file-leading inner attributes from explicit trees.
Use the original source EOF byte even when the source ends with trivia. -/
public def parseItemFileTrees (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic ItemFile := do
  let (innerAttrs, items) ← ItemSequence.parse eofByte trees fun attrs itemTrees => do
    let (decoration, rest) ← decorate attrs itemTrees
    let (item, rest) ← parseItemBody eofByte rest
    return (⟨decoration, item⟩, rest)
  return ⟨⟨0, eofByte⟩, innerAttrs, items⟩

/-- Parse a complete general item file from a grouped source stream. -/
public def parseItemFile (stream : TokenStream) : Except Diagnostic ItemFile :=
  match stream.profile with
  | .rust2024V1 => parseItemFileTrees stream.eofByte stream.trees

end Silmaril.Languages.Rust.Grammar
