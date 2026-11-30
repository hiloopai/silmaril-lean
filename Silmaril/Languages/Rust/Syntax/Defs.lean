module

public import Silmaril.Languages.Rust.Syntax.ExternBlock.Defs

/-!
# Rust 2024 source AST

This carrier records unresolved occurrences in source order. It preserves
explicit parentheses, generic arguments, statement semicolons and block tails.
Source-produced node spans cover the first through last significant token,
including delimiters or terminating semicolons where present.
The constructors also support hand-built examples for downstream adapters.
-/

@[expose] public section

namespace Silmaril.Languages.Rust

/-- An unresolved loop label or jump target. `text` is verbatim after the
apostrophe, including any `r#` marker. -/
structure Label where
  apostropheSpan : Span
  nameSpan : Span
  text : String
  deriving DecidableEq, Repr

/-- The label range including the apostrophe. -/
def Label.span (label : Label) : Span :=
  ⟨label.apostropheSpan.startByte, label.nameSpan.endByte⟩

/-- A loop label declaration includes its written colon. -/
structure LoopLabel where
  name : Label
  colonSpan : Span
  deriving DecidableEq, Repr

/-- A named binding occurrence. The span starts at `mut` when present. -/
structure Binder where
  span : Span
  name : Ident
  mutability : Mutability
  deriving DecidableEq, Repr

/-- A source pattern in the wildcard, identifier and tuple-struct fragment.
A bare name can resolve as a binding or a path. A tuple-struct head is a single
identifier as written. The comma spans include any trailing comma. -/
inductive Pattern where
  | wildcard (span : Span)
  | ident (name : Ident)
  | mutIdent (mutSpan : Span) (name : Ident)
  | tupleStruct (head : Ident) (openParen : Span) (fields : List Pattern)
      (commas : List Span) (closeParen : Span)
  deriving Repr

/-- The pattern range from its first to its last significant token. -/
def Pattern.span : Pattern → Span
  | .wildcard span => span
  | .ident name => name.span
  | .mutIdent mutSpan name => ⟨mutSpan.startByte, name.span.endByte⟩
  | .tupleStruct head _ _ _ closeParen => ⟨head.span.startByte, closeParen.endByte⟩

/-- The numeric literal forms represented by `Expr.numericLit`. -/
inductive NumericLiteralKind where
  | binary
  | octal
  | hexadecimal
  | decimalFloat
  deriving DecidableEq, Repr

mutual

/-- An unresolved source expression. Paths carry explicit type arguments in
source order. Calls retain their callee or receiver expression. The operands of
borrows, dereferences and plain assignments are expressions for later place analysis. -/
inductive Expr where
  | path (span : Span) (name : Ident) (typeArgs : List Ty)
  | unit (span : Span)
  | natLit (span : Span) (digits : String)
  | paren (span : Span) (inner : Expr)
  | borrow (span : Span) (mutability : Mutability) (operand : Expr)
  | deref (span : Span) (operand : Expr)
  | assign (span : Span) (lhs rhs : Expr)
  | block (body : Block)
  | call (span : Span) (callee : Expr) (args : List Expr)
  /-- A method call with the dot and argument group spans. When written, the
  type argument span covers `::<...>`, including both angle brackets. -/
  | methodCall (span : Span) (receiver : Expr) (dotSpan : Span) (method : Ident)
      (typeArgs : Option (Span × List Ty)) (argsSpan : Span) (args : List Expr)
  | multiPath (span : Span) (path : MultiSegmentPath Ty)
  | sourcePath (path : SourcePath Ty)
  | qualifiedPath (path : QualifiedPath Ty)
  /-- A written `&raw const` or `&raw mut` prefix and its unresolved operand.
  The whole span runs from the ampersand through the end of the operand. -/
  | rawBorrow (span ampSpan rawSpan qualifierSpan : Span) (mutability : Mutability)
      (operand : Expr)
  /-- An unsuffixed base-prefixed integer or decimal float with its exact
  token spelling and byte range. Decimal integer tokens use `natLit`. -/
  | numericLit (span : Span) (kind : NumericLiteralKind) (spelling : String)
  | loopExpr (span : Span) (label : Option LoopLabel) (keywordSpan openBrace closeBrace : Span)
      (body : Block)
  | breakExpr (span keywordSpan : Span) (target : Label) (value : Option Expr)
  | continueExpr (span keywordSpan : Span) (target : Label)
  | whileExpr (span : Span) (label : Option LoopLabel) (keywordSpan : Span) (condition : Expr)
      (openBrace closeBrace : Span) (body : Block)
  /-- The pattern is one unmodified identifier, with its original spelling and span. -/
  | forExpr (span : Span) (label : Option LoopLabel) (keywordSpan : Span) (pattern : Ident)
      (inSpan : Span) (iterator : Expr) (openBrace closeBrace : Span) (body : Block)
  | unlabeledBreak (span keywordSpan : Span) (value : Option Expr)
  | unlabeledContinue (keywordSpan : Span)
  | whileLet (span : Span) (label : Option LoopLabel) (whileSpan letSpan : Span)
      (pattern : Pattern) (equalsSpan : Span) (scrutinee : Expr) (openBrace closeBrace : Span)
      (body : Block)
  /-- A `for` with a wildcard, mutable binding or tuple-struct pattern.
  Bare identifiers use `forExpr`. -/
  | forPattern (span : Span) (label : Option LoopLabel) (keywordSpan : Span) (pattern : Pattern)
      (inSpan : Span) (iterator : Expr) (openBrace closeBrace : Span) (body : Block)

/-- A statement in the source fragment. Each `let` has an initializer. Named
bindings can carry a type annotation. An extern item ends at its closing brace. -/
inductive Stmt where
  | letBind (span : Span) (binder : Binder) (annotation : Option Ty) (init : Expr)
  | exprSemi (span : Span) (expr : Expr)
  | empty (span : Span)
  /-- An initialized wildcard or tuple-struct pattern. A bare name or
  `mut name` uses `letBind`. -/
  | letPattern (span letSpan : Span) (pattern : Pattern) (equalsSpan : Span) (init : Expr)
      (semiSpan : Span)
  | externBlock (outerAttrs : List Attribute) (block : ExternBlock)

/-- A brace-delimited block. An absent tail and an explicit unit tail are
distinct, and expression statements retain their terminating semicolon. -/
inductive Block where
  | mk (span : Span) (stmts : List Stmt) (tail : Option Expr)

end

/-- The span including both braces. -/
def Block.span : Block → Span
  | .mk span .. => span

/-- Statements in source order. -/
def Block.stmts : Block → List Stmt
  | .mk _ stmts _ => stmts

/-- The expression following the last statement, when one is written. -/
def Block.tail : Block → Option Expr
  | .mk _ _ tail => tail

/-- The source range of the expression occurrence. -/
def Expr.span : Expr → Span
  | .path span .. | .unit span | .natLit span .. | .paren span .. | .borrow span ..
  | .deref span .. | .assign span .. | .call span .. | .methodCall span .. | .multiPath span ..
  | .rawBorrow span .. | .numericLit span .. | .loopExpr span ..
  | .breakExpr span .. | .continueExpr span .. | .unlabeledBreak span .. | .unlabeledContinue span
  | .whileExpr span .. | .forExpr span .. | .whileLet span .. | .forPattern span .. => span
  | .sourcePath source => source.span
  | .qualifiedPath qualified => qualified.span
  | .block body => body.span

/-- The statement range, including a written terminator and excluding item outer attributes. -/
def Stmt.span : Stmt → Span
  | .letBind span .. | .exprSemi span .. | .empty span | .letPattern span .. => span
  | .externBlock _ block => block.span

/-- A function parameter with a named binder and explicit type. -/
structure Param where
  span : Span
  binder : Binder
  ty : Ty

/-- A free function item with ordered type parameters and term parameters.
`returnTy = none` records omission of the return type. -/
structure FnItem where
  span : Span
  name : Ident
  typeParams : List Ident
  params : List Param
  returnTy : Option Ty
  body : Block

/-- A source file of function items in order. Its source-produced span is
the whole byte range, including leading and trailing trivia. -/
structure File where
  span : Span
  items : List FnItem

end Silmaril.Languages.Rust
