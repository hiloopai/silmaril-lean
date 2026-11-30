module

public import Silmaril.Languages.Rust.Grammar.Visibility.Defs
import Silmaril.Languages.Rust.Grammar.Defs
import Silmaril.Languages.Rust.Grammar.ItemSequence
import Silmaril.Languages.Rust.Grammar.ModuleBody.Defs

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

private def parseComma (eofByte : Nat) (trees : List TokenTree) (context : String) :
    Except Diagnostic (Option Span × List TokenTree) :=
  match trees with
  | [] => .ok (none, [])
  | .leaf commaSpan (.punct ',' _) :: rest => .ok (some commaSpan, rest)
  | _ => .error (expectedItemSyntax eofByte trees (", or end of " ++ context))

private def parseNamedField (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Decorated StructField × List TokenTree) := do
  let (decoration, rest) ← parseItemDecorationPrefix eofByte trees
  let (name, rest) ← parseIdentPrefix eofByte rest
  let .leaf colonSpan (.punct ':' _) :: afterColon := rest
    | throw (expectedItemSyntax eofByte rest ":")
  let (ty, rest) ← parseTyPrefix eofByte afterColon
  let (comma, rest) ← parseComma eofByte rest "struct fields"
  let declarationSpan : Span := ⟨name.span.startByte, ty.span.endByte⟩
  return (⟨decoration, ⟨declarationSpan, name, colonSpan, ty, comma⟩⟩, rest)

private def parseTupleField (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Decorated TupleField × List TokenTree) := do
  let (attrs, rest) ← ItemSequence.parseOuterAttrs eofByte trees
  let (decoration, rest) ←
    match rest with
    -- In this position an empty paren group after bare `pub` is the unit type.
    | .leaf pubSpan (.word "pub") :: afterPub@(.group .paren _ _ [] :: _) =>
      .ok (⟨attrs, some (.pub pubSpan)⟩, afterPub)
    | _ => decorate attrs rest
  let (ty, rest) ← parseTyPrefix eofByte rest
  let (comma, rest) ← parseComma eofByte rest "tuple fields"
  return (⟨decoration, ⟨ty.span, ty, comma⟩⟩, rest)

private def parseList (eofByte : Nat) {α : Type}
    (parseEntry : Nat → List TokenTree → Except Diagnostic (α × List TokenTree)) :
    Nat → List TokenTree → List α → Except Diagnostic (List α)
  | _, [], entriesRev => .ok entriesRev.reverse
  | 0, trees, _ => .error ⟨.parse, .unsupported,
      trees.head?.elim ⟨eofByte, eofByte⟩ TokenTree.span, none, "parser recursion budget exhausted"⟩
  | fuel + 1, trees, entriesRev => do
    let (entry, rest) ← parseEntry eofByte trees
    parseList eofByte parseEntry fuel rest (entry :: entriesRev)

/-- Each entry consumes at least one sibling tree, including any following comma.
The closing delimiter supplies the diagnostic location at the end of the list. -/
private def parseGroupList {α : Type}
    (parseEntry : Nat → List TokenTree → Except Diagnostic (α × List TokenTree))
    (closeSpan : Span) (children : List TokenTree) : Except Diagnostic (List α) :=
  parseList closeSpan.startByte parseEntry children.length children []

private def parseStruct (eofByte : Nat) (keywordSpan : Span) (trees : List TokenTree) :
    Except Diagnostic (StructItem × List TokenTree) := do
  let (name, rest) ← parseIdentPrefix eofByte trees
  match rest with
  | .group .brace openSpan closeSpan children :: rest =>
    let fields ← parseGroupList parseNamedField closeSpan children
    return (⟨⟨keywordSpan.startByte, closeSpan.endByte⟩, keywordSpan, name,
      .named openSpan closeSpan fields⟩, rest)
  | .leaf semiSpan (.punct ';' _) :: rest =>
    return (⟨⟨keywordSpan.startByte, semiSpan.endByte⟩, keywordSpan, name, .unit semiSpan⟩, rest)
  | _ => throw (expectedItemSyntax eofByte rest "struct field braces or ;")

private def parseVariant (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Decorated EnumVariant × List TokenTree) := do
  let (decoration, rest) ← parseItemDecorationPrefix eofByte trees
  let (name, rest) ← parseIdentPrefix eofByte rest
  let (body, endByte, rest) ←
    match rest with
    | .group .paren openSpan closeSpan children :: rest => do
      let fields ← parseGroupList parseTupleField closeSpan children
      pure (EnumVariantBody.tuple openSpan closeSpan fields, closeSpan.endByte, rest)
    | .group .brace openSpan closeSpan children :: rest => do
      let fields ← parseGroupList parseNamedField closeSpan children
      pure (EnumVariantBody.named openSpan closeSpan fields, closeSpan.endByte, rest)
    | _ => pure (.unit, name.span.endByte, rest)
  if let .leaf span (.punct '=' _) :: _ := rest then
    throw ⟨.parse, .unsupported, span, none, "enum variant discriminants are outside this fragment"⟩
  let (comma, rest) ← parseComma eofByte rest "enum variants"
  return (⟨decoration, ⟨⟨name.span.startByte, endByte⟩, name, body, comma⟩⟩, rest)

private def parseEnum (eofByte : Nat) (keywordSpan : Span) (trees : List TokenTree) :
    Except Diagnostic (EnumItem × List TokenTree) := do
  let (name, rest) ← parseIdentPrefix eofByte trees
  match rest with
  | .group .brace openSpan closeSpan children :: rest =>
    let variants ← parseGroupList parseVariant closeSpan children
    return (⟨⟨keywordSpan.startByte, closeSpan.endByte⟩, keywordSpan, name,
      openSpan, closeSpan, variants⟩, rest)
  | .leaf span (.punct '<' _) :: _ | .leaf span (.word "where") :: _ =>
    throw ⟨.parse, .unsupported, span, none, "enum generics and where clauses are outside this fragment"⟩
  | _ => throw (expectedItemSyntax eofByte rest "enum variant braces")

private def parseUseAlias (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Option UseAlias × List TokenTree) := do
  match trees with
  | .leaf asSpan (.word "as") :: .leaf span (.word "_") :: rest =>
    return (some ⟨asSpan, .underscore span⟩, rest)
  | .leaf asSpan (.word "as") :: rest =>
    let (name, rest) ← parseIdentPrefix eofByte rest
    return (some ⟨asSpan, .ident name⟩, rest)
  | _ => return (none, trees)

private def isUseTerminal : TokenTree → Bool
  | .leaf _ (.punct '*' _) | .group .brace _ _ _ => true
  | _ => false

/-- A simple path, or the optional prefix before a glob or brace group. -/
private def parseUseTreeHead (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Sum SimplePath (Option UseTreePrefix) × List TokenTree) := do
  if trees.head?.any isUseTerminal then return (.inr none, trees)
  if let some (span, rest) := splitSimplePathSeparator trees then
    if rest.head?.any isUseTerminal then return (.inr (some (.root span)), rest)
  let (path, rest) ← parseSimplePathPrefixBefore eofByte trees isUseTerminal "import path segment"
  if let some (span, rest) := splitSimplePathSeparator rest then
    return (.inr (some (.path path span)), rest)
  return (.inl path, rest)

-- One level is spent for each enclosing brace group. Its physical opener uses
-- a distinct byte before the item EOF. Iteration within each group uses its
-- own sibling bound in parseGroupList.
private def parseUseTree (eofByte : Nat) : Nat → List TokenTree →
    Except Diagnostic (UseTree × List TokenTree)
  | 0, trees => .error ⟨.parse, .unsupported,
      trees.head?.elim ⟨eofByte, eofByte⟩ TokenTree.span, none, "parser recursion budget exhausted"⟩
  | fuel + 1, trees => do
    let (head, rest) ← parseUseTreeHead eofByte trees
    match head, rest with
    | .inl path, rest =>
      let (alias, rest) ← parseUseAlias eofByte rest
      return (.simple path alias, rest)
    | .inr pathPrefix, .leaf starSpan (.punct '*' _) :: rest =>
      return (.glob pathPrefix starSpan, rest)
    | .inr pathPrefix, .group .brace openSpan closeSpan children :: rest =>
      let entries ← parseGroupList (fun innerEof siblings => do
        let (entry, afterEntry) ← parseUseTree innerEof fuel siblings
        let (comma, afterComma) ← parseComma innerEof afterEntry "use group"
        return ((entry, comma), afterComma)) closeSpan children
      return (.group pathPrefix openSpan closeSpan entries, rest)
    | .inr _, rest => throw (expectedItemSyntax eofByte rest "* or use group")

private def parseUse (eofByte : Nat) (keywordSpan : Span) (trees : List TokenTree) :
    Except Diagnostic (Item × List TokenTree) := do
  let (tree, rest) ← parseUseTree eofByte (eofByte + 1) trees
  let .leaf semiSpan (.punct ';' _) :: rest := rest
    | throw (expectedItemSyntax eofByte rest ";")
  let span : Span := ⟨keywordSpan.startByte, semiSpan.endByte⟩
  let item := match tree with
    | .simple path alias => Item.useItem ⟨span, keywordSpan, path, alias, semiSpan⟩
    | .glob .. | .group .. => Item.useTreeItem ⟨span, keywordSpan, tree, semiSpan⟩
  return (item, rest)

private def parseModule (eofByte : Nat)
    (parseContents : Nat → List TokenTree → Except Diagnostic (List Attribute × List (Decorated Item)))
    (keywordSpan : Span) (trees : List TokenTree) :
    Except Diagnostic (ModuleItem Item × List TokenTree) := do
  let (name, rest) ← parseIdentPrefix eofByte trees
  let (body, rest) ← parseModuleBodyPrefix eofByte parseContents rest
  let endSpan := match body with
    | .declaration semiSpan => semiSpan
    | .inline _ closeSpan _ _ => closeSpan
  return (⟨⟨keywordSpan.startByte, endSpan.endByte⟩, keywordSpan, name, body⟩, rest)

private def parseMacroItem (eofByte : Nat) (visibility : Option Visibility)
    (trees : List TokenTree) : Except Diagnostic (MacroItem × List TokenTree) := do
  let (invocation, rest) ← parseBareMacroInvocationPrefix eofByte trees
  if let some visibility := visibility then
    let span := match visibility with
      | .pub span => span
      | .restricted pubSpan _ _ _ closeSpan | .restrictedIn pubSpan _ _ _ closeSpan =>
        ⟨pubSpan.startByte, closeSpan.endByte⟩
    throw ⟨.parse, .unsupported, span, none, "visibility is not allowed on macro invocation items"⟩
  match invocation.payload.delimiter, rest with
  | .brace, _ => return (⟨invocation, none⟩, rest)
  | _, .leaf semiSpan (.punct ';' _) :: rest => return (⟨invocation, some semiSpan⟩, rest)
  | _, _ => throw (expectedItemSyntax eofByte rest "; after macro invocation")

private def parseAssociatedBody (eofByte : Nat) (allowDeclaration : Bool) (trees : List TokenTree) :
    Except Diagnostic (AssociatedBody × List TokenTree) := do
  let .group .brace openBrace closeBrace children :: rest := trees
    | throw (expectedItemSyntax eofByte trees "associated item braces")
  let (attrs, functions) ← ItemSequence.parseAssociated closeBrace.startByte children fun outer trees => do
    let (decoration, trees) ← decorate outer trees
    let (fn, rest) ← parseAssociatedFnPrefix closeBrace.startByte allowDeclaration trees
    return (⟨decoration, fn⟩, rest)
  return (⟨openBrace, closeBrace, attrs, functions⟩, rest)

private def parseImplPath (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Ty × List TokenTree) := do
  let (ty, rest) ← parseTyPrefix eofByte trees
  let isPlain := match ty with
    -- The single-segment AST stores the full path span even for empty angles.
    | .path span name _ => span == name.span
    | .multiPath _ path => path.first.arguments.isNone && path.second.segment.arguments.isNone &&
        path.rest.all (·.segment.arguments.isNone)
    | _ => false
  if isPlain then return (ty, rest)
  throw ⟨.parse, .unsupported, ty.span, none, "expected an identifier path without type arguments"⟩

private def parseImpl (eofByte : Nat) (keywordSpan : Span) (trees : List TokenTree) :
    Except Diagnostic (ImplItem × List TokenTree) := do
  let (path, rest) ← parseImplPath eofByte trees
  let (traitRef, selfTy, rest) ←
    match rest with
    | .leaf forSpan (.word "for") :: afterFor => do
      let (selfTy, rest) ← parseImplPath eofByte afterFor
      pure (some ⟨path, forSpan⟩, selfTy, rest)
    | _ => pure (none, path, rest)
  let (body, rest) ← parseAssociatedBody eofByte false rest
  return (⟨⟨keywordSpan.startByte, body.closeBrace.endByte⟩, keywordSpan, traitRef, selfTy, body⟩, rest)

private def parseTrait (eofByte : Nat) (keywordSpan : Span) (trees : List TokenTree) :
    Except Diagnostic (TraitItem × List TokenTree) := do
  let (name, rest) ← parseIdentPrefix eofByte trees
  let (body, rest) ← parseAssociatedBody eofByte true rest
  return (⟨⟨keywordSpan.startByte, body.closeBrace.endByte⟩, keywordSpan, name, body⟩, rest)

private def parseItemBody (eofByte : Nat)
    (parseContents : Nat → List TokenTree → Except Diagnostic (List Attribute × List (Decorated Item)))
    (visibility : Option Visibility) (trees : List TokenTree) :
    Except Diagnostic (Item × List TokenTree) :=
  match trees with
  | .leaf _ (.word "fn") :: _ =>
    (parseFnPrefix eofByte trees).map fun (item, rest) => (.fnItem item, rest)
  | .leaf span (.word "struct") :: rest =>
    (parseStruct eofByte span rest).map fun (item, rest) => (.structItem item, rest)
  | .leaf span (.word "use") :: rest =>
    parseUse eofByte span rest
  | .leaf span (.word "enum") :: rest =>
    (parseEnum eofByte span rest).map fun (item, rest) => (.enumItem item, rest)
  | .leaf span (.word "mod") :: rest =>
    (parseModule eofByte parseContents span rest).map fun (item, rest) => (.modItem item, rest)
  | .leaf span (.word "impl") :: rest =>
    (parseImpl eofByte span rest).map fun (item, rest) => (.implItem item, rest)
  | .leaf span (.word "trait") :: rest =>
    (parseTrait eofByte span rest).map fun (item, rest) => (.traitItem item, rest)
  | .leaf span (.word "unsafe") :: .leaf _ (.word "mod") :: _ =>
    .error ⟨.parse, .unsupported, span, none, "unsafe modules are outside this fragment"⟩
  | .leaf _ (.word _) :: _ | .leaf _ (.punct ':' _) :: _ =>
    (parseMacroItem eofByte visibility trees).map fun (item, rest) => (.macroItem item, rest)
  | _ => .error (expectedItemSyntax eofByte trees
      "fn, struct, use, enum, mod, impl, trait, or macro invocation item")

private def parseDecoratedItem (eofByte : Nat) :
    Nat → List Attribute → List TokenTree → Except Diagnostic (Decorated Item × List TokenTree)
  | 0, _, trees => .error ⟨.parse, .unsupported,
      trees.head?.elim ⟨eofByte, eofByte⟩ TokenTree.span, none, "parser recursion budget exhausted"⟩
  | fuel + 1, attrs, trees => do
    let (decoration, rest) ← decorate attrs trees
    let (item, rest) ← parseItemBody eofByte (fun innerEof children =>
      ItemSequence.parseModule innerEof children (parseDecoratedItem innerEof fuel)) decoration.visibility rest
    return (⟨decoration, item⟩, rest)

-- Only entering a physical module brace group spends nesting fuel. Every such
-- opener occupies a distinct source byte before the entry point's EOF.
private def itemBudget (eofByte : Nat) : Nat := eofByte + 1

/-- Parse one item with outer attributes and optional visibility. The suffix
starts at the first sibling after the item. Inner attributes belong to the
surrounding file or inline module. -/
public def parseItemPrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Decorated Item × List TokenTree) := do
  let (attrs, rest) ← ItemSequence.parseOuterAttrs eofByte trees
  parseDecoratedItem eofByte (itemBudget eofByte) attrs rest

/-- Parse all file items and file-leading inner attributes from explicit trees.
Use the original source EOF byte even when the source ends with trivia. -/
public def parseItemFileTrees (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic ItemFile := do
  let (innerAttrs, items) ← ItemSequence.parse eofByte trees (parseDecoratedItem eofByte (itemBudget eofByte))
  return ⟨⟨0, eofByte⟩, innerAttrs, items⟩

/-- Parse a complete general item file from a grouped source stream. -/
public def parseItemFile (stream : TokenStream) : Except Diagnostic ItemFile :=
  match stream.profile with
  | .rust2024V1 => parseItemFileTrees stream.eofByte stream.trees

end Silmaril.Languages.Rust.Grammar
