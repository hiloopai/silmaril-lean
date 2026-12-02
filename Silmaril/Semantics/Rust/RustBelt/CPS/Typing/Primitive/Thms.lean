module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Primitive.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Primitive

/-!
Frozen [`int.v:27–85`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/int.v#L27-85)
and [`bool.v:28–38`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/bool.v#L28-38).
The binary rules use [`BinOpS`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/lang.v#L246-265)
with two evaluated integer operands, in left-to-right order.
-/

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI Packed

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem type_int_instr (z : Int) : TypedVal (GF := GF) (Value.lit (.int z)) integerOwnership :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_int_instr z

theorem type_bool_instr (b : Bool) : TypedVal (GF := GF) (boolLiteral b) boolOwnership :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_bool_instr b

theorem type_int_op_instr (op : IntOp) (E : ExternalCtx) (L : LocalCtx) (p q : Expr) :
    ⊢ typedInstruction E L [.hasty p integerOwnership, .hasty q integerOwnership]
      (.binOp op.binOp p q) (fun v => [.hasty v.toExpr op.resultOwnership]) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.type_int_op_instr op E L p q

theorem type_int_op (op : IntOp) (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF) (p q : Expr) (x : Binder) (e : Expr)
    (closed : e.Closed (Binder.names [x]))
    (extract : TypeCtxExtractCtx E L [.hasty p integerOwnership, .hasty q integerOwnership] T rest) :
    (∀ v : Value, typedBody E L C (.hasty v.toExpr op.resultOwnership :: rest)
        (Expr.substBinder x v.toExpr e)) ⊢
      typedBody E L C T (.letIn x (.binOp op.binOp p q) e) :=
  type_let E L C T rest [.hasty p integerOwnership, .hasty q integerOwnership]
    (fun v => [.hasty v.toExpr op.resultOwnership]) x (.binOp op.binOp p q) e
    closed (type_int_op_instr op E L p q) extract

theorem type_int (z : Int) (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T : TypeCtx GF) (x : Binder) (e : Expr) (closed : e.Closed (Binder.names [x])) :
    (∀ v : Value, typedBody E L C (.hasty v.toExpr integerOwnership :: T) (Expr.substBinder x v.toExpr e)) ⊢
      typedBody E L C T (.letIn x (.lit (.int z)) e) :=
  type_let E L C T T [] (fun v => [.hasty v.toExpr integerOwnership]) x (.lit (.int z)) e
    closed (type_int_instr z E L) (tctx_extract_ctx_nil E L T)

theorem type_bool (b : Bool) (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T : TypeCtx GF) (x : Binder) (e : Expr) (closed : e.Closed (Binder.names [x])) :
    (∀ v : Value, typedBody E L C (.hasty v.toExpr boolOwnership :: T) (Expr.substBinder x v.toExpr e)) ⊢
      typedBody E L C T (.letIn x (boolLiteral b).toExpr e) :=
  type_let E L C T T [] (fun v => [.hasty v.toExpr boolOwnership]) x (boolLiteral b).toExpr e
    closed (type_bool_instr b E L) (tctx_extract_ctx_nil E L T)

theorem type_plus_instr (E : ExternalCtx) (L : LocalCtx) (p q : Expr) :
    ⊢ typedInstruction E L [.hasty p integerOwnership, .hasty q integerOwnership]
      (.binOp .plus p q) (fun v => [.hasty v.toExpr (integerOwnership (GF := GF))]) :=
  type_int_op_instr .plus E L p q

theorem type_plus (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF) (p q : Expr) (x : Binder) (e : Expr)
    (closed : e.Closed (Binder.names [x]))
    (extract : TypeCtxExtractCtx E L [.hasty p integerOwnership, .hasty q integerOwnership] T rest) :
    (∀ v : Value, typedBody E L C (.hasty v.toExpr integerOwnership :: rest)
        (Expr.substBinder x v.toExpr e)) ⊢
      typedBody E L C T (.letIn x (.binOp .plus p q) e) :=
  type_int_op .plus E L C T rest p q x e closed extract

theorem type_minus_instr (E : ExternalCtx) (L : LocalCtx) (p q : Expr) :
    ⊢ typedInstruction E L [.hasty p integerOwnership, .hasty q integerOwnership]
      (.binOp .minus p q) (fun v => [.hasty v.toExpr (integerOwnership (GF := GF))]) :=
  type_int_op_instr .minus E L p q

theorem type_minus (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF) (p q : Expr) (x : Binder) (e : Expr)
    (closed : e.Closed (Binder.names [x]))
    (extract : TypeCtxExtractCtx E L [.hasty p integerOwnership, .hasty q integerOwnership] T rest) :
    (∀ v : Value, typedBody E L C (.hasty v.toExpr integerOwnership :: rest)
        (Expr.substBinder x v.toExpr e)) ⊢
      typedBody E L C T (.letIn x (.binOp .minus p q) e) :=
  type_int_op .minus E L C T rest p q x e closed extract

theorem type_le_instr (E : ExternalCtx) (L : LocalCtx) (p q : Expr) :
    ⊢ typedInstruction E L [.hasty p integerOwnership, .hasty q integerOwnership]
      (.binOp .le p q) (fun v => [.hasty v.toExpr (boolOwnership (GF := GF))]) :=
  type_int_op_instr .le E L p q

theorem type_le (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF) (p q : Expr) (x : Binder) (e : Expr)
    (closed : e.Closed (Binder.names [x]))
    (extract : TypeCtxExtractCtx E L [.hasty p integerOwnership, .hasty q integerOwnership] T rest) :
    (∀ v : Value, typedBody E L C (.hasty v.toExpr boolOwnership :: rest)
        (Expr.substBinder x v.toExpr e)) ⊢
      typedBody E L C T (.letIn x (.binOp .le p q) e) :=
  type_int_op .le E L C T rest p q x e closed extract

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
