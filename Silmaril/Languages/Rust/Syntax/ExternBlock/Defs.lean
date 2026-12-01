module

public import Silmaril.Languages.Rust.Attribute.Defs
public import Silmaril.Languages.Rust.Grammar.MacroInvocation
public import Silmaril.Languages.Rust.Syntax.Type.Defs
public import Silmaril.Languages.Rust.Syntax.Visibility.Defs

/-! # Rust 2024 foreign declarations -/

@[expose] public section

namespace Silmaril.Languages.Rust

/-- The exact ABI literal token, including quotes, escapes and any raw delimiters. -/
structure ExternAbi where
  span : Span
  spelling : String

/-- An explicit member qualifier. Omission is represented by `none`. -/
inductive ForeignSafety where
  | safe (keywordSpan : Span)
  | «unsafe» (keywordSpan : Span)

/-- A written foreign parameter pattern. Named parameters keep raw spelling
information through `Ident`, and wildcards keep the underscore span. -/
inductive ForeignParamPattern where
  | named (name : Ident)
  | wildcard (underscoreSpan : Span)

def ForeignParamPattern.span : ForeignParamPattern → Span
  | .named name => name.span
  | .wildcard span => span

/-- One foreign parameter, from its pattern through its type. Outer attributes
and any following comma retain their own spans. -/
structure ForeignParam where
  span : Span
  pattern : ForeignParamPattern
  colonSpan : Span
  ty : Ty
  commaSpan : Option Span
  outerAttrs : List Attribute := []

/-- An identifier or wildcard and its colon before a terminal `...`. -/
structure ForeignVariadicBinder where
  pattern : ForeignParamPattern
  colonSpan : Span

/-- A terminal variadic marker with its outer attributes, optional binder,
individual dot spans and any trailing comma. A preceding comma belongs
to the last fixed parameter. -/
structure ForeignVariadic where
  firstDot : Span
  secondDot : Span
  thirdDot : Span
  commaSpan : Option Span
  binder : Option ForeignVariadicBinder := none
  outerAttrs : List Attribute := []

/-- From the binder, when written, or the first dot through the last dot. -/
def ForeignVariadic.span (marker : ForeignVariadic) : Span :=
  ⟨marker.binder.elim marker.firstDot.startByte (·.pattern.span.startByte), marker.thirdDot.endByte⟩

/-- The two grouped leaves from a lifetime token. The name retains any raw prefix. -/
structure ForeignLifetime where
  apostropheSpan : Span
  nameSpan : Span
  spelling : String

def ForeignLifetime.span (name : ForeignLifetime) : Span :=
  ⟨name.apostropheSpan.startByte, name.nameSpan.endByte⟩

/-- A lifetime clause entry and its following comma or plus, if written. -/
structure ForeignLifetimeEntry (α : Type) where
  value : α
  separator : Option Span

/-- The written colon and the bounds following it in source order. -/
structure ForeignLifetimeBounds where
  colon : Span
  bounds : List (ForeignLifetimeEntry ForeignLifetime)

def ForeignLifetimeBounds.span (clause : ForeignLifetimeBounds) : Span :=
  let stop := clause.bounds.getLast?.elim clause.colon.endByte
    (fun entry => (entry.separator.getD entry.value.span).endByte)
  ⟨clause.colon.startByte, stop⟩

/-- Outer decoration, the declared lifetime, and its optional outlives bounds. -/
structure ForeignLifetimeParam where
  outerAttrs : List Attribute
  name : ForeignLifetime
  bounds : Option (ForeignLifetimeBounds)

/-- Written angles around lifetime parameters. Entry separators are commas. -/
structure ForeignLifetimeParams where
  openAngle : Span
  params : List (ForeignLifetimeEntry ForeignLifetimeParam)
  closeAngle : Span

/-- A lifetime predicate always has a written colon. Its bound list may be empty. -/
structure ForeignLifetimePredicate where
  name : ForeignLifetime
  bounds : ForeignLifetimeBounds

/-- A written `where` with lifetime predicates. Entry separators are commas. -/
structure ForeignLifetimeWhere where
  whereSpan : Span
  predicates : List (ForeignLifetimeEntry ForeignLifetimePredicate)

/-- A foreign function signature with optional lifetime-only clauses. Its
semicolon is on `ForeignItem`. -/
structure ForeignFnHeader where
  keywordSpan : Span
  name : Ident
  openParen : Span
  closeParen : Span
  params : List ForeignParam
  returnType : Option (Span × Ty)
  variadic : Option ForeignVariadic := none
  lifetimeParams : Option ForeignLifetimeParams := none
  lifetimeWhere : Option ForeignLifetimeWhere := none

/-- The supported declaration heads, with the semicolon stored on `ForeignItem`. -/
inductive ForeignDeclaration where
  | function (header : ForeignFnHeader)
  | static (keywordSpan : Span) (mutSpan : Option Span) (name : Ident) (colonSpan : Span) (ty : Ty)

/-- A declaration from its safety qualifier or declaration keyword through its
semicolon. Outer attributes and written visibility carry their own spans. -/
structure ForeignItem where
  span : Span
  outerAttrs : List Attribute
  safety : Option ForeignSafety
  declaration : ForeignDeclaration
  semiSpan : Span
  visibility : Option Visibility := none

/-- A written foreign macro invocation and its outer decoration. Parentheses
and brackets have a semicolon. Brace invocations end at the closing brace. -/
structure ForeignMacroInvocation where
  outerAttrs : List Attribute
  invocation : MacroInvocation
  semiSpan : Option Span

/-- From the path through the invocation's last written token. -/
def ForeignMacroInvocation.span (item : ForeignMacroInvocation) : Span :=
  ⟨item.invocation.span.startByte, (item.semiSpan.getD item.invocation.payload.closeSpan).endByte⟩

/-- An entry in an extern block's ordered body. -/
inductive ForeignMember where
  | declaration (item : ForeignItem)
  | macroInvocation (item : ForeignMacroInvocation)

def ForeignMember.span : ForeignMember → Span
  | .declaration item => item.span
  | .macroInvocation item => item.span

/-- A block from `unsafe` through the closing brace, excluding outer decoration.
`abi = none` records that the ABI was omitted in the source. `innerAttrs`
holds the attributes at the start of the body in source order. -/
structure ExternBlock where
  span : Span
  unsafeSpan : Span
  externSpan : Span
  abi : Option ExternAbi
  openBrace : Span
  closeBrace : Span
  members : List ForeignMember
  innerAttrs : List Attribute := []

/-- The block's written function and static declarations in source order. -/
def ExternBlock.items (block : ExternBlock) : List ForeignItem :=
  block.members.filterMap fun
    | .declaration item => some item
    | .macroInvocation _ => none

end Silmaril.Languages.Rust
