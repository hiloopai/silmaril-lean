module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.PrimitiveClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.PrimitiveClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Typing OwnedDerivation
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.PrimitiveClient
open Operational (Literal)
open Iris.ProgramLogic

theorem primitive_client_derived : MainDerivation "return" body := by
  intro root
  unfold body
  apply Body.intLiteral (-5) (by decide)
  apply Body.intLiteral 7 (by decide)
  apply Body.intOp .plus (by decide) (.var (by decide)) (.var (by decide))
    (.cons (.perm (.swap _ _ _)) (.cons (.perm (.refl _)) .nil))
  apply Body.intLiteral 6 (by decide)
  apply Body.intOp .minus (by decide) (.var (by decide)) (.var (by decide))
    (.cons (.perm (.swap _ _ _)) (.cons (.perm (.refl _)) .nil))
  apply Body.intLiteral (-3) (by decide)
  apply Body.intOp .le (by decide) (.var (by decide)) (.var (by decide))
    (.cons (.perm (.swap _ _ _)) (.cons (.perm (.refl _)) .nil))
  apply Body.ifBool (.var (by decide)) List.mem_cons_self
  · unfold whenTrue finish
    apply Body.new (n := 1) (by decide)
    apply Body.assign (.layout .boolean rfl) (.var (by decide)) (.var (by decide))
      (.whole (.uninit 1) (.initialized .boolean) rfl)
      (.cons (.perm (.refl _)) (.cons (.perm (.refl _)) .nil))
    apply Body.delete (ty := .initialized .boolean) (by decide) (.perm (.refl _))
    apply Body.new (n := 0) (by decide)
    exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
  · apply Body.releaseValue (p := .var "flag") (ty := .boolean) (.perm (.refl _))
    unfold finish
    apply Body.new (n := 0) (by decide)
    exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)

private theorem pure_step (ctx : CPS.Context) {e out : Expr}
    (step : HeadStep e Heap.empty out Heap.empty []) :
    Language.ErasedStep ([ctx.fill e], Heap.empty) ([ctx.fill out], Heap.empty) :=
  ⟨[], .atomic (iris_primStep_iff.mpr ⟨rfl, .fill ctx step⟩) [] []⟩

private theorem reduce_let_value (x : String) (v : Value) (tail : Expr) (closed : tail.Closed [x]) :
    Reaches ([.letIn (.named x) v.toExpr tail], Heap.empty)
      ([tail.subst x v.toExpr], Heap.empty) :=
  .single (pure_step [] (.control (.beta (by simp [toValue_toExpr]) closed rfl)))

private theorem reduce_let_op (x : String) (tail : Expr) (closed : tail.Closed [x])
    {op : BinOp} {a b r : Literal} (eval : BinOpEval Heap.empty op a b r) :
    Reaches ([.letIn (.named x) (.binOp op (.lit a) (.lit b)) tail], Heap.empty)
      ([tail.subst x (.lit r)], Heap.empty) :=
  let ctx : CPS.Context := [.appR (.recursive .anon [.named x] tail closed) [] []]
  have step : Reaches ([ctx.fill (.binOp op (.lit a) (.lit b))], Heap.empty)
      ([ctx.fill (.lit r)], Heap.empty) :=
    .single (pure_step ctx (.binOp eval))
  step.trans (reduce_let_value x (.lit r) tail closed)

theorem primitive_client_selects_true :
    Reaches ([entry (mainValue primitive_client_derived)], Heap.empty)
      ([((whenTrue.subst "return" exitCont.toExpr).subst "flag" (.lit (.int 1)))], Heap.empty) := by
  rw [entry, main_value_to_expr]
  refine (reduce_let_value "return" exitCont body rfl).trans ?_
  refine (reduce_let_value "a" (.lit (.int (-5))) _ rfl).trans ?_
  refine (reduce_let_value "b" (.lit (.int 7)) _ rfl).trans ?_
  refine (reduce_let_op "sum" _ rfl (.plus (-5) 7)).trans ?_
  refine (reduce_let_value "delta" (.lit (.int 6)) _ rfl).trans ?_
  refine (reduce_let_op "difference" _ rfl (.minus 2 6)).trans ?_
  refine (reduce_let_value "bound" (.lit (.int (-3))) _ rfl).trans ?_
  refine (reduce_let_op "flag" _ rfl (.le (-4) (-3))).trans ?_
  exact .single (pure_step [] (.control (.case (tag := 1) (by decide) rfl)))

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.PrimitiveClient
