module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.LetCont.Example.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.LetCont.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LetContExample

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort CPS.Typing.OpenSort.LetContExample
open Iris Iris.BI Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

@[local simp] private theorem subst_closed_value (v : Value) (x : String) (replacement : Expr) :
    v.toExpr.subst x replacement = v.toExpr :=
  subst_eq_self_of_closed _ _ _ v.closed List.not_mem_nil

private theorem recursive_valid : (binding.recursiveJudgment contract [] []).Valid GF := by
  let target := contract.bind binding.recAmbient (.var .here)
  let args : Vector (Val binding.RecScope) 2 :=
    #v[.var (.there .here), .var (.there (.there (.there (.there .here))))]
  have jump := jump_values (GF := GF) (E := []) (C := [target])
    (T := contract.demand.subst Substitution.weakenVal) target args List.mem_cons_self
    (by
      intro env
      have eq : (contract.demand.subst Substitution.weakenVal).interp env =
          target.demand.interp (env.extendVals (args.map env.resolveVal)) := by
        have evaluated : args.map env.resolveVal =
            #v[env.resolveVal args[0], env.resolveVal args[1]] := by
          apply Vector.toList_inj.mp
          rw [Vector.toList_map]
          rfl
        rw [evaluated]
        rfl
      rw [eq]
      exact tctx_incl_perm [] (target.entry.interp env) (.refl _))
  intro env
  have code : (binding.recursiveJudgment contract [] []).code.interp env =
      (Code.jump target.target (args.map Path.root)).interp env := by
    have paths : (args.map Path.root).toList = [.root args[0], .root args[1]] := by
      rw [Vector.toList_map]
      rfl
    change _ = Expr.app (env.resolveVal target.target).toExpr
      ((args.map Path.root).toList.map (Path.interp env))
    rw [paths]
    change closeCaptures env
        [("loop", .var .here), ("arg", args[0]), ("input", input.replace binding.recAmbient),
          ("frame", args[1])]
        (.app (.var "loop") [.var "arg", .var "frame"]) =
      .app (env.resolveVal (.var .here)).toExpr
        [(env.resolveVal args[0]).toExpr, (env.resolveVal args[1]).toExpr]
    simp [closeCaptures, Expr.subst, Expr.substEach]
  change ⊢ typedBody _ _ _ _ ((binding.recursiveJudgment contract [] []).code.interp env)
  rw [code]
  exact jump env

private theorem enclosing_valid : (binding.enclosingJudgment contract [] locals [] resources).Valid GF := by
  let target := contract.bind Substitution.weakenVal (.var .here)
  let args : Vector (Val (.val :: Scope)) 2 :=
    #v[.var (.there .here), .var (.there (.there .here))]
  have jump := jump_values (GF := GF) (E := []) (C := [target])
    (T := resources.subst Substitution.weakenVal) target args List.mem_cons_self
    (by
      intro env
      have eq : (resources.subst Substitution.weakenVal).interp env =
          target.demand.interp (env.extendVals (args.map env.resolveVal)) := by
        have evaluated : args.map env.resolveVal =
            #v[env.resolveVal args[0], env.resolveVal args[1]] := by
          apply Vector.toList_inj.mp
          rw [Vector.toList_map]
          rfl
        rw [evaluated]
        rfl
      rw [eq]
      exact tctx_incl_perm [] (target.entry.interp env) (.refl _))
  intro env
  have code : (binding.enclosingJudgment contract [] locals [] resources).code.interp env =
      (Code.jump target.target (args.map Path.root)).interp env := by
    have paths : (args.map Path.root).toList = [.root args[0], .root args[1]] := by
      rw [Vector.toList_map]
      rfl
    change _ = Expr.app (env.resolveVal target.target).toExpr
      ((args.map Path.root).toList.map (Path.interp env))
    rw [paths]
    change closeCaptures env [("loop", .var .here), ("input", args[0]), ("frame", args[1])]
        (.app (.var "loop") [.var "input", .var "frame"]) =
      .app (env.resolveVal (.var .here)).toExpr
        [(env.resolveVal args[0]).toExpr, (env.resolveVal args[1]).toExpr]
    simp [closeCaptures, Expr.subst, Expr.substEach]
  change ⊢ typedBody _ _ _ _ ((binding.enclosingJudgment contract [] locals [] resources).code.interp env)
  rw [code]
  exact jump env

theorem loop_valid : loop.Valid GF :=
  letcont binding contract recursive_valid enclosing_valid

theorem program_typed (p q : Location) (lifetime : Lft) :
    ⊢ typedBody [] [(lifetime, [])] []
      (resources.interp (Substitution.environment (instantiate p q lifetime) Env.empty)) (program p q) := by
  have closed := (loop_valid (GF := GF)).subst (instantiate p q lifetime)
  exact closed Env.empty

theorem enters (p q : Location) : ControlStep (program p q) (reentry p q) := by
  apply ControlStep.beta
  · intro arg h
    rcases List.mem_singleton.mp h with rfl
    simp [Expr.toValue, Binder.names, Binder.name?, Expr.Closed, Expr.isClosed, Expr.areClosed]
  · rfl
  · rfl

theorem reenters (p q : Location) : ControlStep (reentry p q) (reentry p q) := by
  apply ControlStep.beta
  · intro arg h
    rcases List.mem_cons.mp h with rfl | tail
    · rfl
    · rcases List.mem_singleton.mp tail with rfl
      rfl
  · rfl
  · rfl

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LetContExample
