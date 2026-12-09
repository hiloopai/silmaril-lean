module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.NestedRead.Example.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.NestedRead.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Let.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Let.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutNestedReadExample

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort CPS.Typing.OpenSort.LayoutNestedReadExample
open Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]

private theorem jump_valid :
    (afterSecond.layoutJudgment second [receiver.subst Substitution.weakenVal]
      (frame.subst Substitution.weakenVal)).Valid GF := by
  intro env
  let k := ((receiver.subst Substitution.weakenVal).subst Substitution.weakenVal).interp env
  let v := env.resolveVal (.var .here)
  change ⊢ typedBody _ _ _ _ ((Expr.app k.continuation.toExpr [.var "v"]).subst "v" v.toExpr)
  have stable := subst_eq_self_of_closed k.continuation.toExpr "v" v.toExpr k.continuation.closed (by simp)
  simp only [Expr.subst, Expr.substEach, stable]
  exact typed_body_jump [] [k] k #v[v] List.mem_cons_self

private theorem second_valid : secondBody.Valid GF :=
  layout_let second afterSecond [receiver.subst Substitution.weakenVal] _ (frame.subst Substitution.weakenVal)
    (ownerRead.sound .unique _ _) jump_valid (.refl _)

private theorem second_code (env : Env GF Scope) (result : Value) :
    secondBody.code.interp (env.extend (s := .val) result) =
      (afterFirst.resolve env).code.interp (env.extend (s := .val) result) := by
  rw [LetTail.interp_result]
  let k := env.resolveVal caller
  change Expr.letIn (.named "v") (.read .na1 result.toExpr) (.app k.toExpr [.var "v"]) =
    (Expr.letIn (.named "v") (.read .na1 (.var "p")) (.app k.toExpr [.var "v"])).subst "p" result.toExpr
  have stable := subst_eq_self_of_closed k.toExpr "p" result.toExpr k.closed (by simp)
  simp [Expr.letIn, Expr.subst, Expr.substEach, Binder.names, Binder.name?, stable]

theorem program_valid : program.Valid GF :=
  layout_let_captures first afterFirst [receiver] (frame ++ first.input) frame secondBody.code
    (outerRead.sound .unique _ _) second_valid second_code List.perm_append_comm

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutNestedReadExample
