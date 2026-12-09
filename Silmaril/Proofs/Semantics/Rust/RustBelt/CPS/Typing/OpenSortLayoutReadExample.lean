module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Read.Example.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Read.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Let.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutReadExample

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort CPS.Typing.OpenSort.LayoutReadExample
open Iris Iris.BI

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem tail_valid : (tail.layoutJudgment instruction [receiverContract] frame).Valid GF := by
  intro env
  let k := (receiverContract.subst Substitution.weakenVal).interp env
  let result := env.resolveVal (.var .here)
  have typed := typed_body_jump [] [k] k (Vector.singleton result) List.mem_cons_self
  have extension : Substitution.weakenVal.environment env = ⟨fun i => env.lookup (.there i)⟩ := by
    exact congrArg (Env.mk (GF := GF) (Γ := Scope))
      (funext fun s => funext fun i => by cases s <;> rfl)
  have resultEnv : (Substitution.weakenVal.environment env).extend (s := .val) result = env := by
    rw [extension]
    cases env with
    | mk lookup =>
      apply congrArg (Env.mk (GF := GF) (Γ := .val :: Scope))
      funext s i
      cases i <;> rfl
  have demand : k.inputs (Vector.singleton result) = (receiverContract.demand.interp env) := by
    let inputs : LayoutResources (.val :: Scope) := receiverContract.demand
    change (inputs.subst (Substitution.weakenVal.liftVals 1)).interp
      (env.extendVals (Vector.singleton result)) = _
    calc
      _ = inputs.interp (Substitution.environment (Substitution.weakenVal.liftVals 1)
          (env.extendVals (Vector.singleton result))) :=
        LayoutResources.interp_subst inputs (Substitution.weakenVal.liftVals 1) _
      _ = inputs.interp ((Substitution.weakenVal.environment env).extendVals (Vector.singleton result)) :=
        congrArg (fun actual => inputs.interp actual)
          (Substitution.environment_liftVals Substitution.weakenVal env (Vector.singleton result))
      _ = _ := congrArg (fun actual => inputs.interp actual) resultEnv
  have code : tail.code.interp env = .app k.continuation.toExpr [result.toExpr] := by
    change (Expr.app (env.resolveVal (receiver.replace Substitution.weakenVal)).toExpr
      [.var "loaded"]).subst "loaded" result.toExpr = _
    simp only [Expr.subst, Expr.substEach]
    rw [subst_eq_self_of_closed _ "loaded" result.toExpr
      (env.resolveVal (receiver.replace Substitution.weakenVal)).closed (by simp)]
    rfl
  rw [demand] at typed
  change ⊢ typedBody [] k.lifetimes [k] (receiverContract.demand.interp env) (tail.code.interp env)
  rw [code]
  exact typed

theorem program_valid : program.Valid GF :=
  layout_let instruction tail [receiverContract] (frame ++ instruction.input) frame
    (readAccess.deref address (.box prefixType)) tail_valid List.perm_append_comm

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutReadExample
