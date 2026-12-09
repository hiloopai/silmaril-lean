module

public import Silmaril.Languages.Rust.Attribute.Defs
public import Silmaril.Languages.Rust.Grammar.MacroInvocation
public import Silmaril.Languages.Rust.Syntax.AssociatedFunction.Defs
public import Silmaril.Languages.Rust.Syntax.Defs
public import Silmaril.Languages.Rust.Syntax.ExternBlock
public import Silmaril.Languages.Rust.Syntax.Generics
public import Silmaril.Languages.Rust.Syntax.Visibility.Defs

/-! # Source syntax for the general item fragment -/

@[expose] public section

namespace Silmaril.Languages.Rust

/-- Prefix shared by items, enum variants, and fields. Attributes are in source order. -/
structure ItemDecoration where
  outerAttrs : List Attribute
  visibility : Option Visibility
  deriving Repr

/-- A declaration with its written prefix. The declaration's own span excludes the prefix. -/
structure Decorated (α : Type) where
  decoration : ItemDecoration
  value : α
  deriving Repr

/-- A named field from its identifier through its type. The following comma,
including a trailing comma before the closing brace, is recorded separately. -/
structure StructField where
  span : Span
  name : Ident
  colonSpan : Span
  ty : Ty
  commaSpan : Option Span
  deriving Repr

/-- An unnamed field shared by structs and enum variants. Its span covers
its type; decoration and the following comma are separate. -/
structure TupleField where
  span : Span
  ty : Ty
  commaSpan : Option Span
  deriving Repr

/-- The admitted nongeneric struct forms. Empty braces, empty parentheses and
an unadorned semicolon remain distinct. -/
inductive StructBody where
  | named (openSpan closeSpan : Span) (fields : List (Decorated StructField))
  | unit (semiSpan : Span)
  | tuple (openSpan closeSpan : Span) (fields : List (Decorated TupleField)) (semiSpan : Span)
  deriving Repr

/-- A struct with neither a generic parameter list nor a `where` clause, from
`struct` through its closing brace or semicolon. -/
structure StructItem where
  span : Span
  keywordSpan : Span
  name : Ident
  body : StructBody
  deriving Repr

/-- A named-field struct with a written generic parameter list, a `where`
clause, or both. Its span runs from `struct` through the closing brace. -/
structure GenericStructItem where
  span : Span
  keywordSpan : Span
  name : Ident
  generics : Option GenericParams
  whereClause : Option WhereClause
  openSpan : Span
  closeSpan : Span
  fields : List (Decorated StructField)
  deriving Repr

/-- A unit struct with a written generic parameter list, a `where` clause, or
both. Its span runs from `struct` through its mandatory semicolon. -/
structure GenericUnitStructItem where
  span : Span
  keywordSpan : Span
  name : Ident
  generics : Option GenericParams
  whereClause : Option WhereClause
  semiSpan : Span
  deriving Repr

/-- Parentheses and braces distinguish empty tuple and named variants from a unit variant. -/
inductive EnumVariantBody where
  | unit
  | tuple (openSpan closeSpan : Span) (fields : List (Decorated TupleField))
  | named (openSpan closeSpan : Span) (fields : List (Decorated StructField))
  deriving Repr

/-- A variant from its identifier through its body, with its following comma separate. -/
structure EnumVariant where
  span : Span
  name : Ident
  body : EnumVariantBody
  commaSpan : Option Span
  deriving Repr

/-- An enum with neither a generic parameter list nor a `where` clause, from
`enum` through its closing brace. -/
structure EnumItem where
  span : Span
  keywordSpan : Span
  name : Ident
  openSpan : Span
  closeSpan : Span
  variants : List (Decorated EnumVariant)
  deriving Repr

/-- An enum with a written generic parameter list, a `where` clause, or both.
Its span runs from `enum` through the closing brace. -/
structure GenericEnumItem where
  span : Span
  keywordSpan : Span
  name : Ident
  generics : Option GenericParams
  whereClause : Option WhereClause
  openSpan : Span
  closeSpan : Span
  variants : List (Decorated EnumVariant)
  deriving Repr

/-- A union declaration from `union` through its closing brace. The written
field list may be empty at the syntax stage. -/
structure UnionItem where
  span : Span
  keywordSpan : Span
  name : Ident
  openSpan : Span
  closeSpan : Span
  fields : List (Decorated StructField)
  deriving Repr

/-- A brace-bodied union with a written generic parameter list, a `where`
clause, or both. The span runs from `union` through the closing brace. -/
structure GenericUnionItem where
  span : Span
  keywordSpan : Span
  name : Ident
  generics : Option GenericParams
  whereClause : Option WhereClause
  openSpan : Span
  closeSpan : Span
  fields : List (Decorated StructField)
  deriving Repr

/-- The written rename target, including the anonymous `_` target. -/
inductive UseAliasTarget where
  | ident (name : Ident)
  | underscore (span : Span)
  deriving Repr

structure UseAlias where
  asSpan : Span
  target : UseAliasTarget
  deriving Repr

/-- A simple use declaration, from `use` through the semicolon. -/
structure UseItem where
  span : Span
  keywordSpan : Span
  path : SimplePath
  alias : Option UseAlias
  semiSpan : Span
  deriving Repr

/-- The written prefix of a glob or group. A root-only `::` is distinct from
the final `::` of a path, which may itself have a leading root. -/
inductive UseTreePrefix where
  | root (separatorSpan : Span)
  | path (path : SimplePath) (separatorSpan : Span)
  deriving Repr

/-- From the first token of the prefix through its terminal separator. -/
def UseTreePrefix.span : UseTreePrefix → Span
  | .root separatorSpan => separatorSpan
  | .path simplePath separatorSpan => ⟨simplePath.span.startByte, separatorSpan.endByte⟩

/-- An unresolved use tree. Only simple branches carry aliases. A group's
entries are ordered and each records its following comma, including a trailing
comma. `none` for a glob or group prefix means the terminal is written bare. -/
inductive UseTree where
  | simple (path : SimplePath) (alias : Option UseAlias)
  | glob (pathPrefix : Option UseTreePrefix) (starSpan : Span)
  | group (pathPrefix : Option UseTreePrefix) (openSpan closeSpan : Span)
      (entries : List (UseTree × Option Span))
  deriving Repr

/-- From the first written token through the alias, star, or closing brace.
An enclosing group's comma and the item's semicolon are separate. -/
def UseTree.span : UseTree → Span
  | .simple path none => path.span
  | .simple path (some alias) =>
    let endByte := match alias.target with
      | .ident name => name.span.endByte
      | .underscore span => span.endByte
    ⟨path.span.startByte, endByte⟩
  | .glob pathPrefix starSpan =>
    ⟨pathPrefix.elim starSpan.startByte (fun p => p.span.startByte), starSpan.endByte⟩
  | .group pathPrefix openSpan closeSpan _ =>
    ⟨pathPrefix.elim openSpan.startByte (fun p => p.span.startByte), closeSpan.endByte⟩

/-- A use declaration from `use` through its semicolon. The item parser uses
this carrier for a top-level glob or group and `UseItem` for a simple path. -/
structure UseTreeItem where
  span : Span
  keywordSpan : Span
  tree : UseTree
  semiSpan : Span
  deriving Repr

/-- An out-of-line declaration records only its semicolon. An inline body
holds its own leading inner attributes and ordered decorated items. -/
inductive ModuleBody (α : Type) where
  | declaration (semiSpan : Span)
  | inline (openSpan closeSpan : Span) (innerAttrs : List Attribute)
      (items : List (Decorated α))

/-- A module from `mod` through the semicolon or closing brace. -/
structure ModuleItem (α : Type) where
  span : Span
  keywordSpan : Span
  name : Ident
  body : ModuleBody α

/-- A bare invocation with its item terminator. Parentheses and brackets require
a semicolon. With braces the closing delimiter ends the item. -/
structure MacroItem where
  invocation : MacroInvocation
  semiSpan : Option Span
  deriving Repr

/-- From the start of the path through the closing delimiter or semicolon. -/
def MacroItem.span (item : MacroItem) : Span :=
  ⟨item.invocation.span.startByte, item.semiSpan.elim item.invocation.span.endByte Span.endByte⟩

/-- A named `macro_rules!` definition with its opaque grouped payload. The
span starts at `macro_rules` and ends at the closing brace or required semicolon. -/
structure MacroRulesItem where
  span : Span
  keywordSpan : Span
  bangSpan : Span
  name : Ident
  payload : MacroPayload
  semiSpan : Option Span
  deriving Repr

/-- The braced body shared by traits and implementations, with leading inner
attributes and decorated associated functions in source order. -/
structure AssociatedBody where
  openBrace : Span
  closeBrace : Span
  innerAttrs : List Attribute
  functions : List (Decorated AssociatedFn)

/-- The written trait path and `for` keyword of a trait implementation. -/
structure ImplTrait where
  path : Ty
  forSpan : Span

/-- An inherent or trait implementation. The parser admits only identifier
paths without type arguments in the header. -/
structure ImplItem where
  span : Span
  keywordSpan : Span
  traitRef : Option ImplTrait
  selfTy : Ty
  body : AssociatedBody

/-- A brace-bodied inherent implementation with written angle parameters, a
`where` clause, or both. `selfTy` retains the shared type path and its tokens. -/
structure GenericImplItem where
  span : Span
  keywordSpan : Span
  generics : Option GenericParams
  selfTy : GenericSpelling Ty
  whereClause : Option WhereClause
  body : AssociatedBody

/-- From `impl` through the last written header token, before the body. -/
def GenericImplItem.headerSpan (item : GenericImplItem) : Span :=
  ⟨item.keywordSpan.startByte, (item.whereClause.elim item.selfTy.ast.span WhereClause.span).endByte⟩

/-- A brace-bodied positive trait implementation with written angle parameters,
a `where` clause, or both. Each path retains its shared AST and grouped spelling. -/
structure GenericTraitImplItem where
  span : Span
  keywordSpan : Span
  generics : Option GenericParams
  traitPath : GenericSpelling Ty
  forSpan : Span
  selfTy : GenericSpelling Ty
  whereClause : Option WhereClause
  body : AssociatedBody

/-- From `impl` through the last written header token, before the body. -/
def GenericTraitImplItem.headerSpan (item : GenericTraitImplItem) : Span :=
  ⟨item.keywordSpan.startByte, (item.whereClause.elim item.selfTy.ast.span WhereClause.span).endByte⟩

/-- The trait path and written `for` of a clause-free impl with path arguments. -/
structure ParameterizedImplTrait where
  path : GenericSpelling (SourcePath Ty)
  forSpan : Span

/-- A brace-bodied inherent or positive trait impl with no header clauses and
at least one written angle argument group on an outer path segment. The paths
retain their angle delimiters, argument ASTs, and original grouped spelling. -/
structure ParameterizedImplItem where
  span : Span
  keywordSpan : Span
  traitRef : Option ParameterizedImplTrait
  selfTy : GenericSpelling (SourcePath Ty)
  body : AssociatedBody

/-- From `impl` through the end of the self type, before the body. -/
def ParameterizedImplItem.headerSpan (item : ParameterizedImplItem) : Span :=
  ⟨item.keywordSpan.startByte, item.selfTy.ast.span.endByte⟩

/-- An ordinary trait declaration from `trait` through the closing brace. -/
structure TraitItem where
  span : Span
  keywordSpan : Span
  name : Ident
  body : AssociatedBody

/-- A brace-bodied trait with a written generic parameter list, `where` clause,
or both. Explicitly empty clauses retain their spans. -/
structure GenericTraitItem where
  span : Span
  keywordSpan : Span
  name : Ident
  generics : Option GenericParams
  whereClause : Option WhereClause
  body : AssociatedBody

/-- Items admitted at file scope and inside inline modules. -/
inductive Item where
  | fnItem (item : FnItem)
  | structItem (item : StructItem)
  | useItem (item : UseItem)
  | enumItem (item : EnumItem)
  | modItem (item : ModuleItem Item)
  | macroItem (item : MacroItem)
  | useTreeItem (item : UseTreeItem)
  | implItem (item : ImplItem)
  | traitItem (item : TraitItem)
  | macroRulesItem (item : MacroRulesItem)
  | unionItem (item : UnionItem)
  | genericStructItem (item : GenericStructItem)
  | genericEnumItem (item : GenericEnumItem)
  | externBlock (item : ExternBlock)
  | genericTraitItem (item : GenericTraitItem)
  | genericImplItem (item : GenericImplItem)
  | genericTraitImplItem (item : GenericTraitImplItem)
  | parameterizedImplItem (item : ParameterizedImplItem)
  | genericUnitStructItem (item : GenericUnitStructItem)
  | genericUnionItem (item : GenericUnionItem)

def Item.span : Item → Span
  | .fnItem item => item.span
  | .structItem item => item.span
  | .useItem item => item.span
  | .enumItem item => item.span
  | .modItem item => item.span
  | .macroItem item => item.span
  | .useTreeItem item => item.span
  | .implItem item => item.span
  | .traitItem item => item.span
  | .macroRulesItem item => item.span
  | .unionItem item => item.span
  | .genericStructItem item => item.span
  | .genericEnumItem item => item.span
  | .externBlock item => item.span
  | .genericTraitItem item => item.span
  | .genericImplItem item => item.span
  | .genericTraitImplItem item => item.span
  | .parameterizedImplItem item => item.span
  | .genericUnitStructItem item => item.span
  | .genericUnionItem item => item.span

/-- A complete source file. Its span includes trivia. Inner attributes precede
every item and all lists retain source order. -/
structure ItemFile where
  span : Span
  innerAttrs : List Attribute
  items : List (Decorated Item)

end Silmaril.Languages.Rust
