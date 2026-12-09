module

public import Silmaril.Languages.Rust.Syntax.Items

@[expose] public section

namespace Silmaril.Languages.Rust

/-- Selected local declarations, using the existing file carriers. A local
function contains a *legacy* block; it cannot recurse into `LocalBlock`. -/
inductive LocalDeclaration where
  | function (value : FnItem)
  | structItem (value : StructItem)
  | genericStruct (value : GenericStructItem)
  | genericUnitStruct (value : GenericUnitStructItem)
  | enumItem (value : EnumItem)
  | genericEnum (value : GenericEnumItem)
  | useItem (value : UseItem)
  | useTree (value : UseTreeItem)

/-- A statement-position invocation, with its own optional written semicolon.
The opaque token payload is not expanded or interpreted as an expression. -/
structure LocalMacroStatement where
  outerAttrs : List Attribute
  invocation : MacroInvocation
  semiSpan : Option Span

/-- The statement range excludes outer attributes and includes its terminator. -/
def LocalMacroStatement.span (m : LocalMacroStatement) : Span :=
  ⟨m.invocation.span.startByte, (m.semiSpan.getD m.invocation.payload.closeSpan).endByte⟩

/-- Additive statement carrier. Neither `Stmt` nor `Expr` refers back to it. -/
inductive LocalBlockEntry where
  | legacy (stmt : Stmt)
  | declaration (item : Decorated LocalDeclaration)
  | macroStatement (item : LocalMacroStatement)

/-- One physical selected block, with a legacy expression tail if written. -/
structure LocalBlock where
  openBrace : Span
  closeBrace : Span
  entries : List LocalBlockEntry
  tail : Option Expr

/-- The whole brace group, excluding surrounding siblings. -/
def LocalBlock.span (block : LocalBlock) : Span := ⟨block.openBrace.startByte, block.closeBrace.endByte⟩

/-- Only legacy entries can be kept without loss. -/
def LocalBlockEntry.projectLegacy : LocalBlockEntry → Option Stmt
  | .legacy stmt => some stmt
  | .declaration _ | .macroStatement _ => none

/-- Never erase a declaration or macro as a way of manufacturing a legacy block. -/
def LocalBlock.projectLegacy (block : LocalBlock) : Option Block :=
  (block.entries.mapM LocalBlockEntry.projectLegacy).map fun stmts => .mk block.span stmts block.tail

end Silmaril.Languages.Rust
