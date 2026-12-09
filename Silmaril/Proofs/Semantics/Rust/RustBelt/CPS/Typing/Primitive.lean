module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Primitive.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Iris.ProgramLogic.Lifting

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed
open Iris Iris.BI Iris.ProgramLogic Iris.Std

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem typed_literal (v : Value) (own : Ownership GF) (owns : ∀ tid, ⊢ own tid [v]) :
    TypedVal v own := by
  intro E L
  iunfold typedInstruction
  iintro %tid _ _ Hpool HL _
  iapply wp_value (show Language.IntoVal v.toExpr v from ⟨rfl⟩)
  iframe
  iapply (type_ctx_value tid v own).mpr
  iapply owns tid

theorem type_int_instr (z : Int) : TypedVal (GF := GF) (Value.lit (.int z)) integerOwnership :=
  typed_literal _ _ (fun _ => by
    iunfold integerOwnership
    ipureintro
    exact ⟨z, rfl⟩)

theorem type_bool_instr (b : Bool) : TypedVal (GF := GF) (boolLiteral b) boolOwnership :=
  typed_literal _ _ (fun _ => by
    iunfold boolOwnership
    ipureintro
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl)

private def result (op : IntOp) (a b : Int) : Int :=
  match op with
  | .plus => a + b
  | .minus => a - b
  | .le => if a ≤ b then 1 else 0

omit [TypeG GF] in
private theorem result_owns (op : IntOp) (a b : Int) (tid : NaInvPoolName) :
    ⊢ op.resultOwnership (GF := GF) tid [.lit (.int (result op a b))] := by
  cases op with
  | plus =>
    change ⊢ integerOwnership (GF := GF) tid [.lit (.int (a + b))]
    iunfold integerOwnership
    ipureintro
    exact ⟨_, rfl⟩
  | minus =>
    change ⊢ integerOwnership (GF := GF) tid [.lit (.int (a - b))]
    iunfold integerOwnership
    ipureintro
    exact ⟨_, rfl⟩
  | le =>
    change ⊢ boolOwnership (GF := GF) tid [.lit (.int (result .le a b))]
    iunfold boolOwnership
    ipureintro
    by_cases h : a ≤ b
    · exact Or.inr (by simp [result, h])
    · exact Or.inl (by simp [result, h])

private theorem eval_int_op (op : IntOp) (a b : Int) (heap : Heap) :
    BinOpEval heap op.binOp (.int a) (.int b) (.int (result op a b)) := by
  cases op
  · exact .plus a b
  · exact .minus a b
  · exact .le a b

private theorem wp_int_op (op : IntOp) (a b : Int) (post : Value → IProp GF) :
    (▷ post (.lit (.int (result op a b)))) ⊢
      WP (Expr.binOp op.binOp (.lit (.int a)) (.lit (.int b))) {{ post }} := by
  iintro H
  iapply wp_pure_head (result := .lit (.int (result op a b)))
  · exact fun heap => .binOp (eval_int_op op a b heap)
  · intro heap r next children step
    cases step with
    | control step => cases step
    | binOp step => cases op <;> cases step <;> exact ⟨rfl, rfl, rfl⟩
  inext
  iapply wp_value (show Language.IntoVal (.lit (.int (result op a b)))
    (.lit (.int (result op a b))) from ⟨rfl⟩)
  iexact H

theorem type_int_op_instr (op : IntOp) (E : ExternalCtx) (L : LocalCtx) (p q : Expr) :
    ⊢ typedInstruction E L [.hasty p integerOwnership, .hasty q integerOwnership]
      (.binOp op.binOp p q) (fun v => [.hasty v.toExpr op.resultOwnership]) := by
  iunfold typedInstruction
  isimp only [typeCtx]
  iintro %tid _ _ Hpool HL ⟨Hp, Hq, _⟩
  iapply wp_bind_item (.binOpL op.binOp q) (e := p) (whole := .binOp op.binOp p q) rfl
  iapply wp_hasty ⊤ tid p integerOwnership _ $$ Hp
  iintro %v _
  iunfold integerOwnership
  iintro %left
  obtain ⟨a, ha⟩ := left
  cases (List.cons.inj ha).1
  isimp only [ContextItem.fill, Value.toExpr]
  iapply wp_bind_item (.binOpR op.binOp (.lit (.int a))) (e := q)
    (whole := .binOp op.binOp (.lit (.int a)) q) rfl
  iapply wp_hasty ⊤ tid q integerOwnership _ $$ Hq
  iintro %w _
  iunfold integerOwnership
  iintro %right
  obtain ⟨b, hb⟩ := right
  cases (List.cons.inj hb).1
  isimp only [ContextItem.fill, Value.toExpr]
  iapply wp_int_op
  inext
  iframe
  iapply (tctx_hasty_val' tid (.lit (.int (result op a b))) (.lit (.int (result op a b)))
    op.resultOwnership rfl).mpr
  iapply result_owns op a b tid

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
