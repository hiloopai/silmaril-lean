module

public import Silmaril.Languages.Rust.Grammar.Visibility.Defs
public import Silmaril.Languages.Rust.Grammar.AssociatedHead.Defs
public import Silmaril.Languages.Rust.Syntax.Items
public import Silmaril.Languages.Rust.Syntax.AssociatedItem.Defs
public import Silmaril.Languages.Rust.Syntax.GeneralizedItem.Defs
import Silmaril.Languages.Rust.Grammar.Defs
import Silmaril.Languages.Rust.Grammar.ExternBlock
import Silmaril.Languages.Rust.Grammar.FreeTypeAlias.Defs
import Silmaril.Languages.Rust.Grammar.Generics
import Silmaril.Languages.Rust.Grammar.ItemSequence
import Silmaril.Languages.Rust.Grammar.ModuleBody.Defs
import Silmaril.Languages.Rust.Grammar.Parser
import Silmaril.Languages.Rust.Grammar.SimplePath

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

private def parseNamedField (context : String) (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Decorated StructField × List TokenTree) := do
  let (decoration, rest) ← parseItemDecorationPrefix eofByte trees
  let (name, rest) ← parseIdentPrefix eofByte rest
  let .leaf colonSpan (.punct ':' _) :: afterColon := rest
    | throw (expectedItemSyntax eofByte rest ":")
  let (ty, rest) ← parseTyPrefix eofByte afterColon
  let (comma, rest) ← parseComma eofByte rest context
  let declarationSpan : Span := ⟨name.span.startByte, ty.span.endByte⟩
  return (⟨decoration, ⟨declarationSpan, name, colonSpan, ty, comma⟩⟩, rest)

/-- Tuple-field decoration, distinguishing restricted visibility from bare `pub`
followed by a parenthesized type. Shared by structs and enum variants. -/
public def parseTupleFieldDecorationPrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (ItemDecoration × List TokenTree) := do
  let (attrs, rest) ← ItemSequence.parseOuterAttrs eofByte trees
  match rest with
  -- A tuple field may start with a parenthesized type after bare `pub`.
  | .leaf pubSpan (.word "pub") :: afterPub@(.group .paren _ _ children :: _) =>
    let isRestriction := match children with
      | .leaf _ (.word "in") :: _ => true
      | [.leaf _ (.word scope)] => isVisibilityPathRoot scope
      | _ => false
    if isRestriction then decorate attrs rest else .ok (⟨attrs, some (.pub pubSpan)⟩, afterPub)
  | _ => decorate attrs rest

private def parseTupleField (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Decorated TupleField × List TokenTree) := do
  let (decoration, rest) ← parseTupleFieldDecorationPrefix eofByte trees
  let (ty, rest) ← parseTyPrefix eofByte rest
  let (comma, rest) ← parseComma eofByte rest "tuple fields"
  return (⟨decoration, ⟨ty.span, ty, comma⟩⟩, rest)

private def parseGroupEntries (eofByte : Nat) {α : Type}
    (parseEntry : Nat → List TokenTree → Except Diagnostic (α × List TokenTree)) :
    Nat → List TokenTree → List α → Except Diagnostic (List α)
  | _, [], entriesRev => .ok entriesRev.reverse
  | 0, trees, _ => .error ⟨.parse, .unsupported,
      trees.head?.elim ⟨eofByte, eofByte⟩ TokenTree.span, none, "parser recursion budget exhausted"⟩
  | fuel + 1, trees, entriesRev => do
    let (entry, rest) ← parseEntry eofByte trees
    parseGroupEntries eofByte parseEntry fuel rest (entry :: entriesRev)

/-- Each entry consumes at least one sibling tree, including any following comma.
The closing delimiter supplies the diagnostic location at the end of the list. -/
private def parseGroupList {α : Type}
    (parseEntry : Nat → List TokenTree → Except Diagnostic (α × List TokenTree))
    (closeSpan : Span) (children : List TokenTree) : Except Diagnostic (List α) :=
  parseGroupEntries closeSpan.startByte parseEntry children.length children []

private def parseTupleStructAfterName (eofByte : Nat) (keywordSpan : Span) (name : Ident)
    (trees : List TokenTree) : Except Diagnostic (StructItem × List TokenTree) := do
  let .group .paren openSpan closeSpan children :: rest := trees
    | throw (expectedItemSyntax eofByte trees "tuple field parentheses")
  let fields ← parseGroupList parseTupleField closeSpan children
  let .leaf semiSpan (.punct ';' _) :: suffix := rest
    | throw (expectedItemSyntax eofByte rest ";")
  return (⟨⟨keywordSpan.startByte, semiSpan.endByte⟩, keywordSpan, name,
    .tuple openSpan closeSpan fields semiSpan⟩, suffix)

/-- Parse one nongeneric tuple struct starting at the unraw `struct` keyword.
Outer item decoration is handled by `parseItemPrefix`, not this entry point. -/
public def parseTupleStructPrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (StructItem × List TokenTree) := do
  let .leaf keywordSpan (.word "struct") :: rest := trees
    | throw (expectedItemSyntax eofByte trees "struct")
  let (name, rest) ← parseIdentPrefix eofByte rest
  parseTupleStructAfterName eofByte keywordSpan name rest

private def parseStruct (eofByte : Nat) (keywordSpan : Span) (trees : List TokenTree) :
    Except Diagnostic (Item × List TokenTree) := do
  let (name, rest) ← parseIdentPrefix eofByte trees
  if let .group .paren .. :: _ := rest then
    let (item, suffix) ← parseTupleStructAfterName eofByte keywordSpan name rest
    return (.structItem item, suffix)
  let (generics, rest) ← parseGenericParamsPrefix eofByte rest
  let (whereClause, rest) ← parseWhereClausePrefix eofByte rest
  match rest, generics.isSome || whereClause.isSome with
  | .group .brace openSpan closeSpan children :: rest, hasClauses =>
    let fields ← parseGroupList (parseNamedField "struct fields") closeSpan children
    let span : Span := ⟨keywordSpan.startByte, closeSpan.endByte⟩
    let item := if hasClauses then
      Item.genericStructItem ⟨span, keywordSpan, name, generics, whereClause, openSpan, closeSpan, fields⟩
    else
      Item.structItem ⟨span, keywordSpan, name, .named openSpan closeSpan fields⟩
    return (item, rest)
  | .leaf semiSpan (.punct ';' _) :: rest, hasClauses =>
    let span : Span := ⟨keywordSpan.startByte, semiSpan.endByte⟩
    let item := if hasClauses then
      Item.genericUnitStructItem ⟨span, keywordSpan, name, generics, whereClause, semiSpan⟩
    else
      Item.structItem ⟨span, keywordSpan, name, .unit semiSpan⟩
    return (item, rest)
  | _, hasClauses =>
    let expected := if hasClauses then "struct field braces or ;" else "struct field braces, parentheses or ;"
    throw (expectedItemSyntax eofByte rest expected)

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
      let fields ← parseGroupList (parseNamedField "struct fields") closeSpan children
      pure (EnumVariantBody.named openSpan closeSpan fields, closeSpan.endByte, rest)
    | _ => pure (.unit, name.span.endByte, rest)
  if let .leaf span (.punct '=' _) :: _ := rest then
    throw ⟨.parse, .unsupported, span, none, "enum variant discriminants are outside this fragment"⟩
  let (comma, rest) ← parseComma eofByte rest "enum variants"
  return (⟨decoration, ⟨⟨name.span.startByte, endByte⟩, name, body, comma⟩⟩, rest)

private def parseEnum (eofByte : Nat) (keywordSpan : Span) (trees : List TokenTree) :
    Except Diagnostic (Item × List TokenTree) := do
  let (name, rest) ← parseIdentPrefix eofByte trees
  let (generics, rest) ← parseGenericParamsPrefix eofByte rest
  let (whereClause, rest) ← parseWhereClausePrefix eofByte rest
  match rest with
  | .group .brace openSpan closeSpan children :: rest =>
    let variants ← parseGroupList parseVariant closeSpan children
    let span : Span := ⟨keywordSpan.startByte, closeSpan.endByte⟩
    let item := if generics.isSome || whereClause.isSome then
      Item.genericEnumItem ⟨span, keywordSpan, name, generics, whereClause, openSpan, closeSpan, variants⟩
    else
      Item.enumItem ⟨span, keywordSpan, name, openSpan, closeSpan, variants⟩
    return (item, rest)
  | _ => throw (expectedItemSyntax eofByte rest "enum variant braces")

/-- Named-field prefix shared by both union carriers. `eofByte` is the end
of the field list, not the EOF of the enclosing item list. -/
public def parseUnionFieldPrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Decorated StructField × List TokenTree) :=
  parseNamedField "union fields" eofByte trees

private def parseUnion (eofByte : Nat) (keywordSpan : Span) (name : Ident)
    (trees : List TokenTree) : Except Diagnostic (Item × List TokenTree) := do
  let (generics, rest) ← parseGenericParamsPrefix eofByte trees
  let (whereClause, rest) ← parseWhereClausePrefix eofByte rest
  let .group .brace openSpan closeSpan children :: suffix := rest
    | throw (expectedItemSyntax eofByte rest "union field braces")
  let fields ← parseGroupList parseUnionFieldPrefix closeSpan children
  let span : Span := ⟨keywordSpan.startByte, closeSpan.endByte⟩
  let item := if generics.isSome || whereClause.isSome then
    Item.genericUnionItem ⟨span, keywordSpan, name, generics, whereClause, openSpan, closeSpan, fields⟩
  else
    Item.unionItem ⟨span, keywordSpan, name, openSpan, closeSpan, fields⟩
  return (item, suffix)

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

/-- Reassemble the module exactly from its written keyword, name and body. -/
@[expose] public def writtenModule {α : Type} (keywordSpan : Span) (name : Ident) (body : ModuleBody α) : ModuleItem α :=
  let endSpan := match body with
    | .declaration semiSpan => semiSpan
    | .inline _ closeSpan _ _ => closeSpan
  ⟨⟨keywordSpan.startByte, endSpan.endByte⟩, keywordSpan, name, body⟩

private def parseModule {α : Type} (eofByte : Nat)
    (parseContents : Nat → List TokenTree → Except Diagnostic (List Attribute × List (Decorated α)))
    (keywordSpan : Span) (trees : List TokenTree) :
    Except Diagnostic (ModuleItem α × List TokenTree) := do
  let (name, rest) ← parseIdentPrefix eofByte trees
  let (body, rest) ← parseModuleBodyPrefix eofByte parseContents rest
  return (writtenModule keywordSpan name body, rest)

private def rejectItemVisibility (visibility : Option Visibility) (context : String) :
    Except Diagnostic Unit := do
  if let some visibility := visibility then
    let span := match visibility with
      | .pub span => span
      | .restricted pubSpan _ _ _ closeSpan | .restrictedIn pubSpan _ _ _ closeSpan =>
        ⟨pubSpan.startByte, closeSpan.endByte⟩
    throw ⟨.parse, .unsupported, span, none, "visibility is not allowed on " ++ context⟩

private def parseMacroItemTerminator (eofByte : Nat) (delimiter : Delimiter)
    (trees : List TokenTree) (context : String) : Except Diagnostic (Option Span × List TokenTree) :=
  match delimiter, trees with
  | .brace, _ => .ok (none, trees)
  | _, .leaf semiSpan (.punct ';' _) :: rest => .ok (some semiSpan, rest)
  | _, _ => .error (expectedItemSyntax eofByte trees ("; after " ++ context))

private def parseMacroItem (eofByte : Nat) (visibility : Option Visibility)
    (trees : List TokenTree) : Except Diagnostic (MacroItem × List TokenTree) := do
  let (invocation, rest) ← parseBareMacroInvocationPrefix eofByte trees
  rejectItemVisibility visibility "macro invocation items"
  let (semiSpan, rest) ← parseMacroItemTerminator eofByte invocation.payload.delimiter rest "macro invocation"
  return (⟨invocation, semiSpan⟩, rest)

private def parseMacroRulesItem (eofByte : Nat) (visibility : Option Visibility)
    (keywordSpan bangSpan : Span) (trees : List TokenTree) :
    Except Diagnostic (MacroRulesItem × List TokenTree) := do
  let (name, rest) ← parseIdentPrefix eofByte trees
  let .group delimiter openSpan closeSpan children :: rest := rest
    | throw (expectedItemSyntax eofByte rest "macro_rules definition delimiter group")
  rejectItemVisibility visibility "macro_rules definitions"
  let (semiSpan, rest) ← parseMacroItemTerminator eofByte delimiter rest "macro_rules definition"
  let span := ⟨keywordSpan.startByte, (semiSpan.getD closeSpan).endByte⟩
  return (⟨span, keywordSpan, bangSpan, name, ⟨delimiter, openSpan, closeSpan, children⟩, semiSpan⟩, rest)

private def parseAssociatedBodyWith {α β : Type} (eofByte : Nat)
    (entry : Nat → List Attribute → List TokenTree → Except Diagnostic (α × List TokenTree))
    (mkBody : Span → Span → List Attribute → List α → β) (trees : List TokenTree) :
    Except Diagnostic (β × List TokenTree) := do
  let .group .brace openBrace closeBrace children :: rest := trees
    | throw (expectedItemSyntax eofByte trees "associated item braces")
  let (attrs, members) ← ItemSequence.parseAssociated closeBrace.startByte children (entry closeBrace.startByte)
  return (mkBody openBrace closeBrace attrs members, rest)

private def parseLegacyAssociatedMember (allowDeclaration : Bool) (eof : Nat)
    (outer : List Attribute) (input : List TokenTree) : Except Diagnostic (Decorated AssociatedFn × List TokenTree) := do
  let (decoration, input) ← decorate outer input
  let (fn, rest) ← parseAssociatedFnPrefix eof allowDeclaration input
  return (⟨decoration, fn⟩, rest)

private def parseAssociatedBody (eofByte : Nat) (allowDeclaration : Bool) (trees : List TokenTree) :
    Except Diagnostic (AssociatedBody × List TokenTree) :=
  parseAssociatedBodyWith eofByte (parseLegacyAssociatedMember allowDeclaration) AssociatedBody.mk trees

private def parseAssociatedType (mode : AssociatedItemMode) (eofByte : Nat) (keyword : Span)
    (trees : List TokenTree) : Except Diagnostic (AssociatedTypeItem × List TokenTree) := do
  let (name, rest) ← parseIdentPrefix eofByte trees
  match mode with
  | .traitDecl =>
    let .leaf semi (.punct ';' _) :: suffix := rest
      | throw (expectedItemSyntax eofByte rest ";")
    return (⟨⟨keyword.startByte, semi.endByte⟩, keyword, name, .required semi⟩, suffix)
  | .traitImpl =>
    let .leaf eq (.punct '=' _) :: afterEq := rest
      | throw (expectedItemSyntax eofByte rest "=")
    let (ty, rest) ← parseTyPrefix eofByte afterEq
    let .leaf semi (.punct ';' _) :: suffix := rest
      | throw (expectedItemSyntax eofByte rest ";")
    return (⟨⟨keyword.startByte, semi.endByte⟩, keyword, name, .definition eq ty semi⟩, suffix)
  | .inherentImpl =>
    throw ⟨.parse, .unsupported, keyword, none, "inherent associated types are outside this fragment"⟩

private def parseAssociatedConstInit (eofByte : Nat) (eq : Span) (trees : List TokenTree) :
    Except Diagnostic (AssociatedConstBody × Span × List TokenTree) := do
  let .leaf _ (.decimal _) :: afterDecimal := trees
    | throw (expectedItemSyntax eofByte trees "unsuffixed decimal initializer")
  let .leaf _ (.punct ';' _) :: _ := afterDecimal
    | throw (expectedItemSyntax eofByte afterDecimal ";")
  -- The expression prefix consumes the literal, not the item terminator.
  let (value, rest) ← Parser.expressionPrefix .legacy 8 eofByte trees
  let .leaf semi (.punct ';' _) :: suffix := rest
    | throw (expectedItemSyntax eofByte rest ";")
  return (.initialized eq value semi, semi, suffix)

private def parseAssociatedConstBody (mode : AssociatedItemMode) (eofByte : Nat)
    (trees : List TokenTree) : Except Diagnostic (AssociatedConstBody × Span × List TokenTree) :=
  match trees with
  | .leaf eq (.punct '=' _) :: rest => parseAssociatedConstInit eofByte eq rest
  | .leaf semi (.punct ';' _) :: rest =>
    if mode == .traitDecl then .ok (.required semi, semi, rest)
    else .error (expectedItemSyntax eofByte trees "=")
  | _ => .error (expectedItemSyntax eofByte trees (if mode == .traitDecl then "= or ;" else "="))

private def parseAssociatedConst (mode : AssociatedItemMode) (eofByte : Nat) (keyword : Span)
    (visibility : Option Visibility) (trees : List TokenTree) :
    Except Diagnostic (AssociatedConstItem × List TokenTree) := do
  let checkVisibility := if mode != .inherentImpl then rejectItemVisibility visibility "trait associated constants" else .ok ()
  let () ← checkVisibility
  let (name, rest) ← parseIdentPrefix eofByte trees
  let none := splitSimplePathSeparator rest
    | throw (expectedItemSyntax eofByte rest ":")
  let .leaf colon (.punct ':' _) :: rest := rest
    | throw (expectedItemSyntax eofByte rest ":")
  let (ty, rest) ← parseTyPrefix eofByte rest
  let (body, semi, rest) ← parseAssociatedConstBody mode eofByte rest
  return (⟨⟨keyword.startByte, semi.endByte⟩, keyword, name, colon, ty, body⟩, rest)

/-- Parse one ordered member with outer attributes already collected by the
body sequence. An unraw `fn`, `type` or `const` commits to its production.
Other heads must form a macro invocation item, not a definition. -/
public def parseAssociatedMemberPrefix (mode : AssociatedItemMode) (eofByte : Nat)
    (outer : List Attribute) (trees : List TokenTree) :
    Except Diagnostic (Decorated AssociatedItem × List TokenTree) := do
  let (decoration, input) ← decorate outer trees
  match input with
  | .leaf keyword (.word "type") :: rest =>
    rejectItemVisibility decoration.visibility "associated types"
    let (item, suffix) ← parseAssociatedType mode eofByte keyword rest
    return (⟨decoration, .typeItem item⟩, suffix)
  | .leaf _ (.word "fn") :: _ =>
    let (fn, rest) ← parseAssociatedFnPrefix eofByte (mode == .traitDecl) input
    return (⟨decoration, .function fn⟩, rest)
  | .leaf keyword (.word "const") :: rest =>
    let (item, suffix) ← parseAssociatedConst mode eofByte keyword decoration.visibility rest
    return (⟨decoration, .constItem item⟩, suffix)
  | _ =>
    let (item, rest) ← parseMacroItem eofByte decoration.visibility input
    return (⟨decoration, .macroItem item⟩, rest)

/-- Parse a physical associated brace group in the chosen context. The child
EOF is the start of the closing brace; siblings after the group are untouched. -/
public def parseOrderedAssociatedBodyPrefix (mode : AssociatedItemMode) (eofByte : Nat)
    (trees : List TokenTree) : Except Diagnostic (OrderedAssociatedBody × List TokenTree) :=
  parseAssociatedBodyWith eofByte (parseAssociatedMemberPrefix mode) OrderedAssociatedBody.mk trees

private abbrev AssociatedBodyParser (α : Type) :=
  AssociatedItemMode → Nat → List TokenTree → Except Diagnostic ((AssociatedBody × α) × List TokenTree)

private def legacyAssociatedBody : AssociatedBodyParser Unit := fun mode eofByte trees => do
  let (body, rest) ← parseAssociatedBody eofByte (mode == .traitDecl) trees
  return ((body, ()), rest)

private def orderedAssociatedBody : AssociatedBodyParser (List (Decorated AssociatedItem)) :=
  fun mode eofByte trees => do
    let (body, rest) ← parseOrderedAssociatedBodyPrefix mode eofByte trees
    return ((body.functionsOnly, body.members), rest)

private def hasImplPathArguments : Ty → Bool
  -- The single-segment AST stores the full path span even for empty angles.
  | .path span name _ => span != name.span
  | .multiPath _ path => path.first.arguments.isSome || path.second.segment.arguments.isSome ||
      path.rest.any (·.segment.arguments.isSome)
  | .sourcePath path => path.first.arguments.isSome || path.rest.any (·.segment.arguments.isSome)
  | _ => false

private def requirePlainImplPath (ty : Ty) : Except Diagnostic Unit := do
  let isPlain := match ty with
    | .path .. | .multiPath .. => !hasImplPathArguments ty
    | _ => false
  unless isPlain do
    throw ⟨.parse, .unsupported, ty.span, none, "expected an identifier path without type arguments"⟩

private def isImplIdentifier : PathName → Bool
  | .ident _ => true
  | _ => false

private def implIdentifierRun : List PathName → Bool
  | [] => false
  | first :: rest => isImplIdentifier first && rest.all isImplIdentifier

private def implParentRun : List PathName → Bool
  | .keyword _ .super :: rest => implParentRun rest
  | names => implIdentifierRun names

private def rootedImplNames : Option Span → List PathName → Bool
  | some _, names => implIdentifierRun names
  | none, .keyword _ .crate :: rest => implIdentifierRun rest
  | none, .keyword _ .self :: rest | none, .keyword _ .super :: rest => implParentRun rest
  | _, _ => false

private def requireSelectedPlainImplType (ty : Ty) : Except Diagnostic Unit :=
  match ty with
  | .sourcePath path =>
    if rootedImplNames path.leadingColonColon (path.first.name :: path.rest.map (·.segment.name)) &&
        path.first.arguments.isNone && path.rest.all (·.segment.arguments.isNone) then .ok ()
    else throw ⟨.parse, .unsupported, ty.span, none, "expected an angle-less rooted impl path"⟩
  | _ => requirePlainImplPath ty

private def checkImplRefTarget : Ty → Except Diagnostic Unit
  | .ref _ _ _ pointee => checkImplRefTarget pointee
  | ty => requireSelectedPlainImplType ty

private def requireReferencePlainSelf : Option ImplTrait → Ty → Except Diagnostic Unit
  | some _, .ref _ _ _ pointee => checkImplRefTarget pointee
  | _, ty => requireSelectedPlainImplType ty

private def isUnqualifiedImplPath : Ty → Bool
  | .path .. | .multiPath .. | .sourcePath .. => true
  | _ => false

private def implPathSpelling (ty : Ty) (trees : List TokenTree) : GenericSpelling Ty :=
  ⟨ty, trees.takeWhile (·.span.endByte ≤ ty.span.endByte)⟩

private def parseParameterizedImplPath (eofByte : Nat) (ty : Ty) (trees : List TokenTree) :
    Except Diagnostic (GenericSpelling (SourcePath Ty)) := do
  -- The header uses Ty for the existing carriers. Recover the full segment
  -- arguments of this already parsed path with the shared path entry point.
  let spelling := implPathSpelling ty trees
  let (path, _) ← parsePathPrefix .ty eofByte spelling.trees
  return ⟨path, spelling.trees⟩

private def expectedImplTraitPath (span : Span) : Diagnostic :=
  ⟨.parse, .unsupported, span, none, "expected an unqualified type path for impl trait reference"⟩

private def rejectQualifiedImplPath (span : Span) : Diagnostic :=
  ⟨.parse, .unsupported, span, none, "qualified self types are outside this impl fragment"⟩

private def checkInitialImplQualification (eofByte : Nat) (trees : List TokenTree) : Except Diagnostic Unit := do
  -- Preserve the rejection of an initial qualification, including the ambiguous `<T>::Assoc`.
  if let .leaf _ (.punct '<' _) :: _ := trees then
    if let .ok (path, rest) := parseQualifiedPathPrefix .ty eofByte trees then
      if let .leaf _ (.word "for") :: _ := rest then
        throw (expectedImplTraitPath path.span)
      throw (rejectQualifiedImplPath path.span)

private def parseImplTarget (eofByte : Nat) (firstTy : Ty) (firstStart rest : List TokenTree) :
    Except Diagnostic (Option ImplTrait × Ty × List TokenTree × List TokenTree) :=
  match rest with
  | .leaf forSpan (.word "for") :: afterFor => do
    let (selfTy, rest) ← parseTyPrefix eofByte afterFor
    return (some ⟨firstTy, forSpan⟩, selfTy, afterFor, rest)
  | _ => .ok (none, firstTy, firstStart, rest)

private def checkImplTypes (plain : Ty → Except Diagnostic Unit)
    (plainSelf : Option ImplTrait → Ty → Except Diagnostic Unit) (extended : Bool) (traitRef : Option ImplTrait) (selfTy : Ty) :
    Except Diagnostic Unit := do
  if extended then
    if let some traitRef := traitRef then
      unless isUnqualifiedImplPath traitRef.path do
        throw (expectedImplTraitPath traitRef.path.span)
    unless isUnqualifiedImplPath selfTy do
      if let .qualifiedPath path := selfTy then
        throw (rejectQualifiedImplPath path.span)
      throw ⟨.parse, .unsupported, selfTy.span, none,
        "expected an unqualified type path for impl self type"⟩
  else
    if let some traitRef := traitRef then
      plain traitRef.path
    plainSelf traitRef selfTy

private def parseImplHeadAt (plain : Ty → Except Diagnostic Unit)
    (plainSelf : Option ImplTrait → Ty → Except Diagnostic Unit) (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (ImplHead × List TokenTree) := do
  checkInitialImplQualification eofByte trees
  let (generics, firstStart) ← parseGenericParamsPrefix eofByte trees
  let (firstTy, rest) ← parseTyPrefix eofByte firstStart
  let (traitRef, selfTy, selfStart, rest) ← parseImplTarget eofByte firstTy firstStart rest
  let (whereClause, rest) ← parseWhereClausePrefix eofByte rest
  let hasClauses := generics.isSome || whereClause.isSome
  let hasPathArguments := hasImplPathArguments firstTy ||
    (traitRef.isSome && hasImplPathArguments selfTy)
  checkImplTypes plain plainSelf (hasClauses || hasPathArguments) traitRef selfTy
  let kind := if hasClauses then .generic else if hasPathArguments then .parameterized else .plain
  return (⟨generics, firstStart, traitRef, selfTy, selfStart, whereClause, kind⟩, rest)

/-- Parse the existing impl head after `impl`, leaving the body input intact. -/
public def parseImplHeadPrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (ImplHead × List TokenTree) :=
  parseImplHeadAt requirePlainImplPath (fun _ => requirePlainImplPath) eofByte trees

/-- Opt in to selected rooted/keyword clause-free, angle-less paths.
All other branches keep the existing impl head grammar. -/
public def parseRootedImplHeadPrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (ImplHead × List TokenTree) :=
  parseImplHeadAt requireSelectedPlainImplType (fun _ => requireSelectedPlainImplType) eofByte trees

/-- Select the rooted profile plus angle-less, clause-free reference self
heads in positive trait impls only. The shared type prefix parses the reference. -/
public def parseReferenceImplHeadPrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (ImplHead × List TokenTree) :=
  parseImplHeadAt requireSelectedPlainImplType requireReferencePlainSelf eofByte trees

private def parseImplUsing {α : Type}
    (parseHead : Nat → List TokenTree → Except Diagnostic (ImplHead × List TokenTree))
    (parseBody : AssociatedBodyParser α) (eofByte : Nat) (keywordSpan : Span) (trees : List TokenTree) :
    Except Diagnostic ((Item × α) × List TokenTree) := do
  let (head, rest) ← parseHead eofByte trees
  let ((body, extra), rest) ← parseBody head.mode eofByte rest
  let ⟨generics, firstStart, traitRef, selfTy, selfStart, whereClause, kind⟩ := head
  let span : Span := ⟨keywordSpan.startByte, body.closeBrace.endByte⟩
  if kind = .generic then
    let selfTy := implPathSpelling selfTy selfStart
    if let some traitRef := traitRef then
      let traitPath := implPathSpelling traitRef.path firstStart
      return ((.genericTraitImplItem
        ⟨span, keywordSpan, generics, traitPath, traitRef.forSpan, selfTy, whereClause, body⟩, extra), rest)
    return ((.genericImplItem ⟨span, keywordSpan, generics, selfTy, whereClause, body⟩, extra), rest)
  if kind = .parameterized then
    let selfTy ← parseParameterizedImplPath eofByte selfTy selfStart
    let traitRef ← traitRef.mapM fun traitRef => do
      let path ← parseParameterizedImplPath eofByte traitRef.path firstStart
      pure (⟨path, traitRef.forSpan⟩ : ParameterizedImplTrait)
    return ((.parameterizedImplItem ⟨span, keywordSpan, traitRef, selfTy, body⟩, extra), rest)
  return ((.implItem ⟨span, keywordSpan, traitRef, selfTy, body⟩, extra), rest)

private def parseImplWith {α : Type} (parseBody : AssociatedBodyParser α) :=
  parseImplUsing parseImplHeadPrefix parseBody

/-- Parse the current trait head after `trait`, leaving the body input intact. -/
public def parseTraitHeadPrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (TraitHead × List TokenTree) := do
  let (name, rest) ← parseIdentPrefix eofByte trees
  let (generics, rest) ← parseGenericParamsPrefix eofByte rest
  let (whereClause, rest) ← parseWhereClausePrefix eofByte rest
  return (⟨name, generics, whereClause⟩, rest)

private def parseTraitWith {α : Type} (parseBody : AssociatedBodyParser α)
    (eofByte : Nat) (keywordSpan : Span) (trees : List TokenTree) :
    Except Diagnostic ((Item × α) × List TokenTree) := do
  let (head, rest) ← parseTraitHeadPrefix eofByte trees
  let ((body, extra), rest) ← parseBody .traitDecl eofByte rest
  let ⟨name, generics, whereClause⟩ := head
  let span : Span := ⟨keywordSpan.startByte, body.closeBrace.endByte⟩
  let item := if head.hasClauses then
    Item.genericTraitItem ⟨span, keywordSpan, name, generics, whereClause, body⟩
  else
    Item.traitItem ⟨span, keywordSpan, name, body⟩
  return ((item, extra), rest)

private def parseOrderedAssociatedItemUsing
    (parseHead : Nat → List TokenTree → Except Diagnostic (ImplHead × List TokenTree))
    (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Decorated OrderedAssociatedItem × List TokenTree) := do
  let (decoration, input) ← parseItemDecorationPrefix eofByte trees
  let ((item, members), rest) ←
    match input with
    | .leaf keyword (.word "trait") :: tail => parseTraitWith orderedAssociatedBody eofByte keyword tail
    | .leaf keyword (.word "impl") :: tail => parseImplUsing parseHead orderedAssociatedBody eofByte keyword tail
    | _ => throw (expectedItemSyntax eofByte input "trait or impl")
  return (⟨decoration, ⟨item, members⟩⟩, rest)

/-- Opt in to ordered members without changing the legacy impl head profile. -/
public def parseOrderedAssociatedItemPrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Decorated OrderedAssociatedItem × List TokenTree) :=
  parseOrderedAssociatedItemUsing parseImplHeadPrefix eofByte trees

/-- Ordered members with the selected rooted impl extension. No change to the
legacy ordered entry, or to file, module, or local dispatch. -/
public def parseRootedOrderedAssociatedItemPrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Decorated OrderedAssociatedItem × List TokenTree) :=
  parseOrderedAssociatedItemUsing parseRootedImplHeadPrefix eofByte trees

/-- The ordered entry selecting reference self types, without changing any
other entry's admission. -/
public def parseReferenceOrderedAssociatedItemPrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Decorated OrderedAssociatedItem × List TokenTree) :=
  parseOrderedAssociatedItemUsing parseReferenceImplHeadPrefix eofByte trees

private def parseItemBody (eofByte : Nat)
    (parseContents : Nat → List TokenTree → Except Diagnostic (List Attribute × List (Decorated Item)))
    (visibility : Option Visibility) (trees : List TokenTree) :
    Except Diagnostic (Item × List TokenTree) :=
  match trees with
  | .leaf _ (.word "fn") :: _ =>
    (parseFnPrefix eofByte trees).map fun (item, rest) => (.fnItem item, rest)
  | .leaf span (.word "struct") :: rest =>
    parseStruct eofByte span rest
  | .leaf span (.word "use") :: rest =>
    parseUse eofByte span rest
  | .leaf span (.word "enum") :: rest =>
    parseEnum eofByte span rest
  | .leaf span (.word "mod") :: rest =>
    (parseModule eofByte parseContents span rest).map fun (item, rest) => (.modItem item, rest)
  | .leaf span (.word "impl") :: rest =>
    (parseImplWith legacyAssociatedBody eofByte span rest).map fun ((item, ()), suffix) => (item, suffix)
  | .leaf span (.word "trait") :: rest =>
    (parseTraitWith legacyAssociatedBody eofByte span rest).map fun ((item, ()), suffix) => (item, suffix)
  | .leaf span (.word "unsafe") :: .leaf _ (.word "mod") :: _ =>
    .error ⟨.parse, .unsupported, span, none, "unsafe modules are outside this fragment"⟩
  -- The exact header also introduces function definitions. Distinguish those
  -- before handing block syntax and malformed block prefixes to the shared parser.
  | .leaf span (.word "unsafe") :: .leaf _ (.word "extern") :: .leaf _ (.word "fn") :: _
  | .leaf span (.word "unsafe") :: .leaf _ (.word "extern") ::
      .leaf _ (.literal ..) :: .leaf _ (.word "fn") :: _ =>
    .error ⟨.parse, .unsupported, span, none, "unsafe extern functions are outside this fragment"⟩
  | .leaf _ (.word "unsafe") :: .leaf _ (.word "extern") :: _ => do
    rejectItemVisibility visibility "extern blocks"
    let (block, rest) ← parseExternBlockPrefix eofByte trees
    return (.externBlock block, rest)
  | .leaf span (.word "extern") :: .group .brace .. :: _
  | .leaf span (.word "extern") :: .leaf _ (.literal ..) :: .group .brace .. :: _ =>
    .error ⟨.parse, .unsupported, span, none, "extern blocks require unsafe in Edition 2024"⟩
  -- Look ahead for a word, including an invalid name, before committing to the definition.
  | .leaf span (.word "macro_rules") :: .leaf bangSpan (.punct '!' _) :: (name@(.leaf _ (.word _)) :: rest) =>
    (parseMacroRulesItem eofByte visibility span bangSpan (name :: rest)).map
      fun (item, rest) => (.macroRulesItem item, rest)
  | .leaf _ (.word _) :: _ | .leaf _ (.punct ':' _) :: _ => do
    -- Rust 1.85 commits to a union only after the unraw keyword and an identifier.
    if let .leaf span (.word "union") :: afterKeyword := trees then
      if let .ok (name, afterName) := parseIdentPrefix eofByte afterKeyword then
        return ← parseUnion eofByte span name afterName
    (parseMacroItem eofByte visibility trees).map fun (item, rest) => (.macroItem item, rest)
  | _ => .error (expectedItemSyntax eofByte trees
      "fn, struct, use, enum, union, mod, impl, trait, unsafe extern block, macro invocation, or macro_rules definition")

/-- Heads that commit before ordinary item dispatch. Raw words never select
one of these productions. -/
public inductive ItemHead where
  | moduleItem (keyword : Span) (tail : List TokenTree)
  | traitItem (keyword : Span) (tail : List TokenTree)
  | implItem (keyword : Span) (tail : List TokenTree)
  | freeTypeAlias (keyword : Span) (tail : List TokenTree)
  | ordinary

/-- Split the committed keyword from its untouched tail. -/
@[expose] public def splitItemHead : List TokenTree → ItemHead
  | .leaf span (.word "mod") :: rest => .moduleItem span rest
  | .leaf span (.word "trait") :: rest => .traitItem span rest
  | .leaf span (.word "impl") :: rest => .implItem span rest
  | .leaf span (.word "type") :: rest => .freeTypeAlias span rest
  | _ => .ordinary

-- The ordinary branch excludes `mod`, so it cannot enter the unused callback.
private def parseOrdinaryItem (eofByte : Nat) (visibility : Option Visibility) (trees : List TokenTree) :
    Except Diagnostic (Item × List TokenTree) :=
  parseItemBody eofByte (fun childEof children => .error (expectedItemSyntax childEof children "ordinary item"))
    visibility trees

/-- Exact ordinary-item delegate, called only in the ordinary branch. -/
public def OrdinaryItemPrefix (eofByte : Nat) (visibility : Option Visibility)
    (trees : List TokenTree) (item : Item) (rest : List TokenTree) : Prop :=
  parseOrdinaryItem eofByte visibility trees = .ok (item, rest)

/-- Exact ordered trait delegate after `trait`. Includes the existing header
and ordered-body parsers and retains their shared diagnostics. -/
public def OrderedTraitTail (eofByte : Nat) (keyword : Span) (trees : List TokenTree)
    (item : OrderedAssociatedItem) (rest : List TokenTree) : Prop :=
  parseTraitWith orderedAssociatedBody eofByte keyword trees =
    .ok ((item.headerAndFunctions, item.members), rest)

/-- Exact selected ordered impl delegate after `impl`, using the reference
header profile and the shared ordered-body parser. -/
public def OrderedImplTail (eofByte : Nat) (keyword : Span) (trees : List TokenTree)
    (item : OrderedAssociatedItem) (rest : List TokenTree) : Prop :=
  parseImplUsing parseReferenceImplHeadPrefix orderedAssociatedBody eofByte keyword trees =
    .ok ((item.headerAndFunctions, item.members), rest)

private def parseGeneralizedItemBody (eofByte : Nat)
    (parseContents : Nat → List TokenTree → Except Diagnostic (List Attribute × List (Decorated GeneralizedItem)))
    (visibility : Option Visibility) (trees : List TokenTree) :
    Except Diagnostic (GeneralizedItem × List TokenTree) :=
  match splitItemHead trees with
  | .moduleItem span rest =>
    (parseModule eofByte parseContents span rest).map fun (item, rest) => (.moduleItem item, rest)
  | .implItem span rest =>
    (parseImplUsing parseReferenceImplHeadPrefix orderedAssociatedBody eofByte span rest).map
      fun ((item, members), suffix) => (.associated ⟨item, members⟩, suffix)
  | .traitItem span rest =>
    (parseTraitWith orderedAssociatedBody eofByte span rest).map
      fun ((item, members), suffix) => (.associated ⟨item, members⟩, suffix)
  | .freeTypeAlias span rest =>
    (parseFreeTypeAliasTail eofByte span rest).map fun (item, suffix) => (.freeTypeAlias item, suffix)
  | .ordinary => (parseOrdinaryItem eofByte visibility trees).map fun (item, rest) => (.ordinary item, rest)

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

private def parseGeneralizedDecoratedItem (eofByte : Nat) :
    Nat → List Attribute → List TokenTree → Except Diagnostic (Decorated GeneralizedItem × List TokenTree)
  | 0, _, trees => .error ⟨.parse, .unsupported,
      trees.head?.elim ⟨eofByte, eofByte⟩ TokenTree.span, none, "parser recursion budget exhausted"⟩
  | fuel + 1, attrs, trees => do
    let (decoration, rest) ← decorate attrs trees
    let (item, rest) ← parseGeneralizedItemBody eofByte (fun innerEof children =>
      ItemSequence.parseModule innerEof children (parseGeneralizedDecoratedItem innerEof fuel))
      decoration.visibility rest
    return (⟨decoration, item⟩, rest)

/-- Parse one selected generalized item at an explicit module nesting budget. -/
public def parseGeneralizedItemPrefixWithFuel (fuel eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Decorated GeneralizedItem × List TokenTree) := do
  let (attrs, rest) ← ItemSequence.parseOuterAttrs eofByte trees
  parseGeneralizedDecoratedItem eofByte fuel attrs rest

/-- Parse one selected generalized item, leaving the exact sibling suffix. -/
public def parseGeneralizedItemPrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (Decorated GeneralizedItem × List TokenTree) :=
  parseGeneralizedItemPrefixWithFuel (itemBudget eofByte) eofByte trees

/-- Parse a complete selected file. This does not change default admission. -/
public def parseGeneralizedItemFileTrees (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic GeneralizedItemFile := do
  let (innerAttrs, items) ← ItemSequence.parse eofByte trees (parseGeneralizedDecoratedItem eofByte (itemBudget eofByte))
  return ⟨⟨0, eofByte⟩, innerAttrs, items⟩

/-- The selected file entry over a grouped source stream. -/
public def parseGeneralizedItemFile (stream : TokenStream) : Except Diagnostic GeneralizedItemFile :=
  match stream.profile with
  | .rust2024V1 => parseGeneralizedItemFileTrees stream.eofByte stream.trees

private def allFunctions (members : List (Decorated AssociatedItem)) : Bool :=
  members.all (fun entry => match entry.value with | .function _ => true | _ => false)

private def legacyAssociatedItem (item : OrderedAssociatedItem) : Option Item := do
  if !allFunctions item.members then none else
  match item.headerAndFunctions with
  | .implItem impl => do
    let _ ← (impl.traitRef.mapM fun tr => requirePlainImplPath tr.path).toOption
    let _ ← (requirePlainImplPath impl.selfTy).toOption
    some item.headerAndFunctions
  | .traitItem _ | .genericTraitItem _ | .genericImplItem _ | .genericTraitImplItem _
  | .parameterizedImplItem _ => some item.headerAndFunctions
  | _ => none

mutual

/-- Project without dropping ordered members or silently widening the legacy
plain impl grammar. Failure anywhere in a module propagates to its parent. -/
public def projectLegacyItem : GeneralizedItem → Option Item
  | .ordinary item => some item
  | .associated item => legacyAssociatedItem item
  | .freeTypeAlias _ => none
  | .moduleItem ⟨span, keyword, name, .declaration semi⟩ =>
    some (.modItem ⟨span, keyword, name, .declaration semi⟩)
  | .moduleItem ⟨span, keyword, name, .inline opening closing attrs children⟩ => do
    let children ← projectLegacyItems children
    some (.modItem ⟨span, keyword, name, .inline opening closing attrs children⟩)

/-- Project the children in exact source order, failing if any cannot project. -/
public def projectLegacyItems : List (Decorated GeneralizedItem) → Option (List (Decorated Item))
  | [] => some []
  | ⟨decoration, value⟩ :: rest => do
    let value ← projectLegacyItem value
    let rest ← projectLegacyItems rest
    some (⟨decoration, value⟩ :: rest)

end

/-- Project the entire file, preserving its EOF, attributes and item order. -/
public def projectLegacyItemFile (file : GeneralizedItemFile) : Option ItemFile :=
  (projectLegacyItems file.items).map fun items => ⟨file.span, file.innerAttrs, items⟩

end Silmaril.Languages.Rust.Grammar
