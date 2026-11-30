module

public import Mathlib.Logic.Relation
public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ExpressionHead.Defs

/-!
# POPL 2020 evaluation contexts and thread reduction

The frames and their action follow the frozen
[`ectx_item` and `fill_item`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/expr_semantics.v#L84).
The evaluated operands in right frames are results, including places. The
value requirements for individual redexes come from `HeadStep`.
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

inductive ContextItem where
  | callL (args : List Expr)
  | callR (callee : Result) (evaluated : List Result) (remaining : List Expr)
  | endCall
  | binOpL (op : BinOp) (right : Expr)
  | binOpR (op : BinOp) (left : Result)
  | projL (index : Expr)
  | projR (value : Result)
  | concL (right : Expr)
  | concR (left : Result)
  | copy
  | writeL (value : Expr)
  | writeR (place : Result)
  | free
  | deref (ty : PointeeType)
  | ref
  | retag (pointer : PointerKind) (ty : PointeeType) (kind : RetagKind)
  | letRhs (binder : Binder) (body : Expr)
  | caseIndex (branches : List Expr)

def ContextItem.plug (item : ContextItem) (hole : Expr) : Expr :=
  match item with
  | .callL args => .call hole args
  | .callR callee evaluated remaining => .call callee.toExpr (evaluated.map Result.toExpr ++ hole :: remaining)
  | .endCall => .endCall hole
  | .binOpL op right => .binOp op hole right
  | .binOpR op left => .binOp op left.toExpr hole
  | .projL index => .proj hole index
  | .projR value => .proj value.toExpr hole
  | .concL right => .conc hole right
  | .concR left => .conc left.toExpr hole
  | .copy => .copy hole
  | .writeL value => .write hole value
  | .writeR place => .write place.toExpr hole
  | .free => .free hole
  | .deref ty => .deref hole ty
  | .ref => .ref hole
  | .retag pointer ty kind => .retag hole pointer ty kind
  | .letRhs binder body => .letE binder hole body
  | .caseIndex branches => .case hole branches

abbrev Context := List ContextItem

/-- Frames run from innermost to outermost, as in Iris
[`fill`](https://gitlab.mpi-sws.org/iris/iris/blob/aa7871c78035e3b23650f40291096293b5a4b50b/theories/program_logic/ectxi_language.v#L92). -/
def Context.plug : Context → Expr → Expr
  | [], hole => hole
  | item :: rest, hole => Context.plug rest (item.plug hole)

/-- Iris [`Ectx_step`](https://gitlab.mpi-sws.org/iris/iris/blob/aa7871c78035e3b23650f40291096293b5a4b50b/theories/program_logic/ectx_language.v#L114)
with both fill equalities inlined. The frozen head rules fix the observation
list to a singleton and the spawn list to empty. -/
inductive PrimStep (fns : FunctionEnv) :
    Expr → State → List ExprEvent → Expr → State → List Expr → Prop where
  | context (ctx : Context) {redex result : Expr} {before after : State} {event : ExprEvent}
      (head : HeadStep fns before redex event after result) :
      PrimStep fns (ctx.plug redex) before [event] (ctx.plug result) after []

abbrev ThreadConfig := Expr × State

/-- The state, expression and function table share the configuration's tag bound. -/
def ThreadConfig.Wf (config : ThreadConfig) (fns : FunctionEnv) (scope : List String) : Prop :=
  config.2.Wf ∧ config.1.Wf scope config.2.nextTag ∧ fns.Wf config.2.nextTag

/-- The frozen [`tstep`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/defs.v#L88)
wraps one primitive step, hiding its observation and spawn lists. -/
inductive ThreadStep (fns : FunctionEnv) (before after : ThreadConfig) : Prop where
  | step {events : List ExprEvent} {spawned : List Expr}
      (prim : PrimStep fns before.1 before.2 events after.1 after.2 spawned) :
      ThreadStep fns before after

/-- The source `rtc (tstep fns)`, with zero or more steps. -/
abbrev ThreadStep.RTC (fns : FunctionEnv) := Relation.ReflTransGen (ThreadStep fns)

/-- The source `tc (tstep fns)`, with at least one step. -/
abbrev ThreadStep.TC (fns : FunctionEnv) := Relation.TransGen (ThreadStep fns)

end Silmaril.Semantics.Rust.StackedBorrows.POPL20
