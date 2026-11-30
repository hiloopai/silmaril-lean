module

public import Silmaril.Languages.Rust.BorrowLowering.Thms

public section

namespace Silmaril.Languages.Rust.BorrowLowering

open Silmaril.Semantics.Rust

private def certify {ε α : Type} (result : Except ε α) :
    Except ε { value // result = .ok value } :=
  match result with
  | .ok value => .ok ⟨value, rfl⟩
  | .error error => .error error

private def lowerStatement (items : List FnItem) (ctx : Context) (stmt : Stmt) :
    Except Error { result : Context × Option LocatedAction //
      Statement items ctx stmt result.1 result.2 } :=
  match stmt with
  | .letBind _ binder annotation (.borrow _ .mutable place) => do
    let ⟨(), binding⟩ ← certify (checkReferenceBinder ctx binder annotation)
    let ⟨parent, resolved⟩ ← certify (resolvePlace ctx place)
    return ⟨(ctx.bindReference binder parent, _), .borrow binding resolved⟩
  | .letBind _ _ _ (.borrow span .immutable _)
  | .letBind _ _ _ (.rawBorrow span ..) => .error ⟨.unsupportedBorrow, span⟩
  | .letBind span .. | .letPattern span .. => .error ⟨.unsupportedStatement, span⟩
  | .externBlock _ block => .error ⟨.unsupportedStatement, block.span⟩
  | .exprSemi _ (.assign _ lhs rhs) => do
    let ⟨_value, scalarValue⟩ ← certify (scalar items ctx rhs)
    let ⟨_via, resolved⟩ ← certify (resolvePlace ctx lhs)
    return ⟨(ctx, _), .write scalarValue resolved⟩
  | .exprSemi span (.unit unitSpan) => .ok ⟨(ctx, none), .unit span unitSpan⟩
  | .exprSemi _ place => do
    let ⟨_via, resolved⟩ ← certify (resolvePlace ctx place)
    return ⟨(ctx, _), .read resolved⟩
  | .empty span => .ok ⟨(ctx, none), .empty span⟩

private def lowerTail (ctx : Context) (tail : Option Expr) :
    Except Error { actions // Tail ctx tail actions } :=
  match tail with
  | none => .ok ⟨[], .absent⟩
  | some (.unit span) => .ok ⟨[], .unit span⟩
  | some place => do
    let ⟨_via, resolved⟩ ← certify (resolvePlace ctx place)
    return ⟨_, .read resolved⟩

private def lowerBody (items : List FnItem) (tail : Option Expr) (ctx : Context)
    (stmts : List Stmt) : Except Error { actions // Body items ctx stmts tail actions } :=
  match stmts with
  | [] => do
    let ⟨actions, last⟩ ← lowerTail ctx tail
    return ⟨actions, .tail last⟩
  | stmt :: rest => do
    let ⟨(next, action), first⟩ ← lowerStatement items ctx stmt
    let ⟨laterActions, later⟩ ← lowerBody items tail next rest
    return ⟨action.toList ++ laterActions, .cons first later⟩

/-- Lower the named source fragment and construct its derivation in the same pass. -/
def lower (items : List FnItem) (block : Block) : Except Error { plan // Lowers items block plan } :=
  match block with
  | .mk span (.letBind _ binder annotation init :: stmts) tail => do
    let ⟨(), binding⟩ ← certify (checkCellBinder binder annotation)
    let ⟨value, initialValue⟩ ← certify (scalar items ⟨[], 1⟩ init)
    let ⟨actions, body⟩ ← lowerBody items tail (Context.initial binder) stmts
    return ⟨⟨span, value, actions⟩, .cell binding initialValue body⟩
  | .mk span [] _ => .error ⟨.expectedCell, span⟩
  | .mk _ (stmt :: _) _ => .error ⟨.expectedCell, stmt.span⟩

/-- Project a derived source plan into Stacked's write-and-retag trace language. -/
def toStacked {items : List FnItem} {block : Block} (source : { plan // Lowers items block plan }) :
    Except Error { actions // source.val.projectStacked = .ok actions ∧
      StackedBorrows.AdmittedTrace actions } := do
  let ⟨actions, projected⟩ ← certify source.val.projectStacked
  return ⟨actions, projected, stacked_project_admitted source.property projected⟩

/-- Replay the Tree trace once. Success certifies Tree's admission predicate.
Failure is the model's own fault. -/
def Plan.checkTree (plan : Plan) : Except TreeBorrows.Fault
    { replay // plan.replayTree = .ok replay ∧
      TreeBorrows.AdmittedTrace plan.treeInitial plan.treeActions } := do
  let ⟨replay, equation⟩ ← certify plan.replayTree
  return ⟨replay, equation, (tree_admitted_iff plan).mpr ⟨replay, equation⟩⟩

end Silmaril.Languages.Rust.BorrowLowering
