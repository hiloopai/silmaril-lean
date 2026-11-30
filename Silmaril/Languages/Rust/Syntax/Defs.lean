module

public import Silmaril.Languages.Rust.Source.Defs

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

/-- An identifier occurrence. `text` excludes the optional `r#` prefix,
`raw` records its presence and `span` includes it. -/
structure Ident where
  span : Span
  text : String
  raw : Bool
  deriving DecidableEq, Repr

/-- A lifetime occurrence. `text` excludes the leading apostrophe,
which is included in `span`. -/
structure Lifetime where
  span : Span
  text : String
  deriving DecidableEq, Repr

/-- A source `mut` marker. The immutable case denotes a shared reference
when used in a borrow expression or reference type. -/
inductive Mutability where
  | immutable
  | mutable
  deriving DecidableEq, Repr

/-- A named binding occurrence. The span starts at `mut` when present. -/
structure Binder where
  span : Span
  name : Ident
  mutability : Mutability
  deriving DecidableEq, Repr

/-- A written angle argument clause. `turbofish` records the preceding `::`
when present. `commas` contains all comma spans in order, including a trailing
comma when written. A segment can carry an explicit clause with zero arguments. -/
structure PathArguments (α : Type) where
  turbofish : Option Span
  openAngle : Span
  args : List α
  commas : List Span
  closeAngle : Span
  deriving Repr

/-- An identifier segment with its optional written generic clause. -/
structure PathSegment (α : Type) where
  name : Ident
  arguments : Option (PathArguments α)
  deriving Repr

/-- A following segment and the `::` connector immediately before it. -/
structure PathStep (α : Type) where
  separator : Span
  segment : PathSegment α
  deriving Repr

/-- An unresolved path with at least two identifier segments in source order. -/
structure MultiSegmentPath (α : Type) where
  first : PathSegment α
  second : PathStep α
  rest : List (PathStep α)
  deriving Repr

/-- An unresolved source type. A single identifier path retains its ordered
type arguments. A reference without a written lifetime carries `none`. -/
inductive Ty where
  | path (span : Span) (name : Ident) (args : List Ty)
  | unit (span : Span)
  | ref (span : Span) (lifetime : Option Lifetime) (mutability : Mutability) (pointee : Ty)
  | multiPath (span : Span) (path : MultiSegmentPath Ty)
  deriving Repr

/-- The source range of the type occurrence. -/
def Ty.span : Ty → Span
  | .path span .. | .unit span | .ref span .. | .multiPath span .. => span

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

/-- A statement with a written semicolon. A `let` may omit its type annotation
and has an initializer in this fragment. -/
inductive Stmt where
  | letBind (span : Span) (binder : Binder) (annotation : Option Ty) (init : Expr)
  | exprSemi (span : Span) (expr : Expr)
  | empty (span : Span)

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
  | .deref span .. | .assign span .. | .call span .. | .methodCall span .. | .multiPath span .. => span
  | .block body => body.span

/-- The statement range including its semicolon. -/
def Stmt.span : Stmt → Span
  | .letBind span .. | .exprSemi span .. | .empty span => span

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
