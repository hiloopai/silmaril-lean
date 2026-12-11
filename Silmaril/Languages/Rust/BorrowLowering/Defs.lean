module

public import Silmaril.Languages.Rust.Syntax.Defs
public import Silmaril.Semantics.Rust.StackedBorrows.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.Defs

/-!
# Rust single-cell mutable trace fragment

The source boundary is a straight-line block with one mutable byte cell.
See `docs/projects/compilers/rust-source-borrow-lowering.md` for the admitted syntax and
the two model contracts.
-/

public section

namespace Silmaril.Languages.Rust.BorrowLowering

open Silmaril.Semantics.Rust

inductive ErrorKind where
  | expectedCell
  | expectedByte
  | invalidByteLiteral
  | expectedPlace
  | unknownLocal
  | duplicateLocal
  | unsupportedStatement
  | unsupportedBorrow
  | unsupportedPath
  | expectedIdentityCall
  | unknownFunction
  | ambiguousFunction
  | invalidIdentity
  | expectedByteTypeArgument
  | expectedOneArgument
  | unsupportedStackedAction
  | unsupportedNumericLiteral
  | unsupportedControlFlow
  deriving DecidableEq, Repr

structure Error where
  kind : ErrorKind
  span : Span
  deriving DecidableEq, Repr

/-- The cell binding and mutable reference bindings belong to different place forms. -/
inductive Local where
  | cell
  | reference (tag : TreeBorrows.Tag)

structure Context where
  bindings : List (String × Local)
  nextTag : Nat

def Context.lookup (ctx : Context) (name : Ident) : Option Local :=
  (ctx.bindings.find? fun binding => binding.1 == name.text).map Prod.snd

def Context.initial (binder : Binder) : Context :=
  ⟨[(binder.name.text, .cell)], 1⟩

def Context.fresh (ctx : Context) (parent : TreeBorrows.Tag) : TreeBorrows.Tag :=
  parent ++ [ctx.nextTag]

def Context.bindReference (ctx : Context) (binder : Binder) (parent : TreeBorrows.Tag) :
    Context :=
  ⟨(binder.name.text, .reference (ctx.fresh parent)) :: ctx.bindings, ctx.nextTag + 1⟩

/-- A byte operation and the expression that caused it. -/
structure LocatedAction where
  span : Span
  action : TreeBorrows.Action
  deriving Repr

/-- A plan can be replayed even when model admission will fail. -/
structure Plan where
  span : Span
  initial : UInt8
  actions : List LocatedAction
  deriving Repr

def Plan.treeActions (plan : Plan) : List TreeBorrows.Action :=
  plan.actions.map LocatedAction.action

/-- Use the path's globally issued final index as the Stacked tag (root `0`).
The Stacked action alphabet excludes explicit reads and shared retags. -/
def LocatedAction.projectStacked (entry : LocatedAction) : Except Error StackedBorrows.Action :=
  match entry.action with
  | .retag parent .mutable => .ok (.retag (parent.getLastD 0))
  | .write via value => .ok (.write (via.getLastD 0) (Int.ofNat value.toNat))
  | _ => .error ⟨.unsupportedStackedAction, entry.span⟩

def Plan.projectStacked (plan : Plan) : Except Error (List StackedBorrows.Action) :=
  plan.actions.mapM LocatedAction.projectStacked

def Plan.stackedInitial (plan : Plan) : StackedBorrows.State :=
  StackedBorrows.State.initial (Int.ofNat plan.initial.toNat)

def Plan.treeInitial (plan : Plan) : TreeBorrows.State :=
  TreeBorrows.State.initial plan.initial

def Plan.replayTree (plan : Plan) :
    Except TreeBorrows.Fault (TreeBorrows.State × List TreeBorrows.Observation) :=
  plan.treeInitial.run plan.treeActions

/-- Resolve the built-in byte type from an unrooted single identifier. -/
def isByteType : Ty → Bool
  | .path _ name [] => name.text == "u8" && !name.raw
  | _ => false

/-- Strip grouping only where the fragment permits it. -/
def unparen : Expr → Expr
  | .paren _ inner => unparen inner
  | expr => expr

private def resolveReference (ctx : Context) (expr : Expr) : Except Error TreeBorrows.Tag :=
  match unparen expr with
  | .path _ name [] =>
    match ctx.lookup name with
    | some (.reference tag) => .ok tag
    | some .cell => .error ⟨.expectedPlace, expr.span⟩
    | none => .error ⟨.unknownLocal, name.span⟩
  | .sourcePath path => .error ⟨.unsupportedPath, path.span⟩
  | .qualifiedPath path => .error ⟨.unsupportedPath, path.span⟩
  | .rawBorrow span .. => .error ⟨.unsupportedBorrow, span⟩
  | .numericLit span .. => .error ⟨.unsupportedNumericLiteral, span⟩
  | .loopExpr span .. | .whileExpr span .. | .whileLet span .. | .forExpr span ..
  | .forPattern span .. | .breakExpr span .. | .continueExpr span ..
  | .unlabeledBreak span .. | .unlabeledContinue span =>
    .error ⟨.unsupportedControlFlow, span⟩
  | _ => .error ⟨.expectedPlace, expr.span⟩

/-- Resolve the cell itself or the dereference of a bound mutable reference. -/
def resolvePlace (ctx : Context) (expr : Expr) : Except Error TreeBorrows.Tag :=
  match unparen expr with
  | .path _ name [] =>
    match ctx.lookup name with
    | some .cell => .ok TreeBorrows.Tag.root
    | some (.reference _) => .error ⟨.expectedPlace, expr.span⟩
    | none => .error ⟨.unknownLocal, name.span⟩
  | .deref _ operand => resolveReference ctx operand
  | .sourcePath path => .error ⟨.unsupportedPath, path.span⟩
  | .qualifiedPath path => .error ⟨.unsupportedPath, path.span⟩
  | .rawBorrow span .. => .error ⟨.unsupportedBorrow, span⟩
  | .numericLit span .. => .error ⟨.unsupportedNumericLiteral, span⟩
  | .loopExpr span .. | .whileExpr span .. | .whileLet span .. | .forExpr span ..
  | .forPattern span .. | .breakExpr span .. | .continueExpr span ..
  | .unlabeledBreak span .. | .unlabeledContinue span =>
    .error ⟨.unsupportedControlFlow, span⟩
  | _ => .error ⟨.expectedPlace, expr.span⟩

private def namesTypeParam (param : Ident) : Ty → Bool
  | .path _ name [] => name.text == param.text
  | _ => false

/-- A free function of shape `fn f<T>(v: T) -> T { v }`, up to names and
parentheses around the return expression. -/
def isIdentity (item : FnItem) : Bool :=
  match item.typeParams, item.params, item.returnTy, item.body with
  | [param], [arg], some ret, .mk _ [] (some body) =>
    match unparen body with
    | .path _ name [] =>
      arg.binder.mutability == .immutable && namesTypeParam param arg.ty &&
        namesTypeParam param ret && name.text == arg.binder.name.text
    | _ => false
  | _, _, _, _ => false

private def checkIdentityCall (items : List FnItem) (ctx : Context) (callee : Expr) :
    Except Error Unit := do
  let (span, name, typeArgs) ← match unparen callee with
    | .path span name typeArgs => pure (span, name, typeArgs)
    | .sourcePath path => throw ⟨.unsupportedPath, path.span⟩
    | .qualifiedPath path => throw ⟨.unsupportedPath, path.span⟩
    | .rawBorrow span .. => throw ⟨.unsupportedBorrow, span⟩
    | .numericLit span .. => throw ⟨.unsupportedNumericLiteral, span⟩
    | .loopExpr span .. | .whileExpr span .. | .whileLet span .. | .forExpr span ..
    | .forPattern span .. | .breakExpr span .. | .continueExpr span ..
    | .unlabeledBreak span .. | .unlabeledContinue span =>
      throw ⟨.unsupportedControlFlow, span⟩
    | _ => throw ⟨.expectedIdentityCall, callee.span⟩
  if (ctx.lookup name).isSome then
    throw ⟨.expectedIdentityCall, name.span⟩
  match items.filter (fun item => item.name.text == name.text) with
  | [] => throw ⟨.unknownFunction, name.span⟩
  | [item] =>
    unless isIdentity item do
      throw ⟨.invalidIdentity, name.span⟩
  | _ :: _ :: _ => throw ⟨.ambiguousFunction, name.span⟩
  match typeArgs with
  | [ty] => unless isByteType ty do throw ⟨.expectedByteTypeArgument, ty.span⟩
  | _ => throw ⟨.expectedByteTypeArgument, span⟩

/-- Evaluate a closed byte expression. Calls resolve to a unique identity item,
check one explicit byte type argument and evaluate exactly one byte operand. -/
def scalar (items : List FnItem) (ctx : Context) : Expr → Except Error UInt8
  | .paren _ inner => scalar items ctx inner
  | .natLit span digits => do
    unless digits.toList.all Char.isDigit do
      throw ⟨.invalidByteLiteral, span⟩
    let some value := digits.toNat? | throw ⟨.invalidByteLiteral, span⟩
    if value < 256 then .ok (UInt8.ofNat value) else .error ⟨.invalidByteLiteral, span⟩
  | .call _ callee [arg] => do
    checkIdentityCall items ctx callee
    scalar items ctx arg
  | .call span _ _ => .error ⟨.expectedOneArgument, span⟩
  | .sourcePath path => .error ⟨.unsupportedPath, path.span⟩
  | .qualifiedPath path => .error ⟨.unsupportedPath, path.span⟩
  | .rawBorrow span .. => .error ⟨.unsupportedBorrow, span⟩
  | .numericLit span .. => .error ⟨.unsupportedNumericLiteral, span⟩
  | .loopExpr span .. | .whileExpr span .. | .whileLet span .. | .forExpr span ..
  | .forPattern span .. | .breakExpr span .. | .continueExpr span ..
  | .unlabeledBreak span .. | .unlabeledContinue span =>
    .error ⟨.unsupportedControlFlow, span⟩
  | expr => .error ⟨.expectedByte, expr.span⟩

/-- The first statement must declare the sole cell. The optional annotation,
when present, resolves to the built-in byte type. -/
def checkCellBinder (binder : Binder) (annotation : Option Ty) : Except Error Unit := do
  unless binder.mutability == .mutable do
    throw ⟨.expectedCell, binder.span⟩
  if let some ty := annotation then
    unless isByteType ty do throw ⟨.expectedCell, ty.span⟩

def checkReferenceBinder (ctx : Context) (binder : Binder) (annotation : Option Ty) :
    Except Error Unit := do
  if (ctx.lookup binder.name).isSome then
    throw ⟨.duplicateLocal, binder.name.span⟩
  if let some ty := annotation then
    throw ⟨.unsupportedStatement, ty.span⟩

/-- Rules for statements after the cell initializer. Each emits at most one
operation and only a mutable borrow extends the context. -/
inductive Statement (items : List FnItem) (ctx : Context) :
    Stmt → Context → Option LocatedAction → Prop where
  | borrow {span borrowSpan : Span} {binder : Binder} {annotation : Option Ty}
      {place : Expr} {parent : TreeBorrows.Tag}
      (binding : checkReferenceBinder ctx binder annotation = .ok ())
      (resolved : resolvePlace ctx place = .ok parent) :
      Statement items ctx (.letBind span binder annotation (.borrow borrowSpan .mutable place))
        (ctx.bindReference binder parent) (some ⟨borrowSpan, .retag parent .mutable⟩)
  | write {span assignSpan : Span} {lhs rhs : Expr} {value : UInt8} {via : TreeBorrows.Tag}
      (scalarValue : scalar items ctx rhs = .ok value)
      (resolved : resolvePlace ctx lhs = .ok via) :
      Statement items ctx (.exprSemi span (.assign assignSpan lhs rhs)) ctx
        (some ⟨assignSpan, .write via value⟩)
  | read {span : Span} {place : Expr} {via : TreeBorrows.Tag}
      (resolved : resolvePlace ctx place = .ok via) :
      Statement items ctx (.exprSemi span place) ctx (some ⟨place.span, .read via⟩)
  | unit (span unitSpan : Span) : Statement items ctx (.exprSemi span (.unit unitSpan)) ctx none
  | empty (span : Span) : Statement items ctx (.empty span) ctx none

/-- A tail can emit the final byte read. The model observation records its value. -/
inductive Tail (ctx : Context) : Option Expr → List LocatedAction → Prop where
  | absent : Tail ctx none []
  | unit (span : Span) : Tail ctx (some (.unit span)) []
  | read {place : Expr} {via : TreeBorrows.Tag}
      (resolved : resolvePlace ctx place = .ok via) :
      Tail ctx (some place) [⟨place.span, .read via⟩]

/-- Execute source statements in order, then process the block tail. -/
inductive Body (items : List FnItem) :
    Context → List Stmt → Option Expr → List LocatedAction → Prop where
  | tail {ctx : Context} {tail : Option Expr} {actions : List LocatedAction}
      (last : Tail ctx tail actions) : Body items ctx [] tail actions
  | cons {ctx next : Context} {stmt : Stmt} {stmts : List Stmt} {tail : Option Expr}
      {action : Option LocatedAction} {rest : List LocatedAction}
      (first : Statement items ctx stmt next action) (later : Body items next stmts tail rest) :
      Body items ctx (stmt :: stmts) tail (action.toList ++ rest)

/-- Syntax-directed planning from a Rust block using the supplied free function items. -/
inductive Lowers (items : List FnItem) : Block → Plan → Prop where
  | cell {blockSpan stmtSpan : Span} {binder : Binder} {annotation : Option Ty}
      {init : Expr} {value : UInt8} {stmts : List Stmt} {tail : Option Expr}
      {actions : List LocatedAction}
      (binding : checkCellBinder binder annotation = .ok ())
      (initialValue : scalar items ⟨[], 1⟩ init = .ok value)
      (body : Body items (Context.initial binder) stmts tail actions) :
      Lowers items (.mk blockSpan (.letBind stmtSpan binder annotation init :: stmts) tail)
        ⟨blockSpan, value, actions⟩

end Silmaril.Languages.Rust.BorrowLowering
