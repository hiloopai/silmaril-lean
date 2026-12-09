module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Example.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Consequence.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.JumpExample

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort CPS.Typing.OpenSort.JumpExample
open Iris Iris.BI Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem value_eval (v : Value) : evalPath v.toExpr = some v := by
  cases v with
  | lit => rfl
  | recursive self params e closed => exact toValue_toExpr (.recursive self params e closed)

private theorem path_zero (env : Env GF Scope) :
    (paths.map (Path.interp env))[0] = sourcePath.interp env := by
  rw [Vector.getElem_map]
  rfl

private theorem path_one (env : Env GF Scope) :
    (paths.map (Path.interp env))[1] = framePath.interp env := by
  rw [Vector.getElem_map]
  rfl

private theorem can_eval (env : Env GF Scope) (i : Fin 2) :
    ∃ own, .hasty ((paths.map (Path.interp env))[i.val]) own ∈ source.interp env := by
  obtain ⟨i, bound⟩ := i
  cases i with
  | zero =>
    exact ⟨(loan.interp env).ty.own, (path_zero env).symm ▸ List.mem_cons_self⟩
  | succ i =>
    have zero : i = 0 := by omega
    subst i
    exact ⟨(allocation.interp env).ty.own,
      (path_one env).symm ▸ List.mem_cons_of_mem _ List.mem_cons_self⟩

private theorem demand_at (env : Env GF Scope) (args : Vector Value 2) :
    demand.interp (env.extendVals args) =
      [.hasty args[0].toExpr (loan.interp env).ty.own,
       .hasty args[1].toExpr (allocation.interp env).ty.own] := by
  have ambient : capture.environment (env.extendVals args) = env := by cases env; rfl
  have second : args.tail.head = args[1] := by
    simp only [Vector.head, Vector.tail_eq_cast_extract, Vector.getElem_cast, Vector.getElem_extract]
  change [TypeCtxEntry.hasty args[0].toExpr ((loan.rename capture).interp (env.extendVals args)).ty.own,
      TypeCtxEntry.hasty args.tail.head.toExpr
        ((allocation.rename capture).interp (env.extendVals args)).ty.own] = _
  rw [Ty.interp_rename, Ty.interp_rename, ambient, second]

private theorem transfer (env : Env GF Scope) (args : Vector Value 2)
    (evals : ∀ i : Fin 2, evalPath ((paths.map (Path.interp env))[i.val]) = some args[i.val]) :
    TypeCtxIncl (external.interp env) (locals.interp env) (source.interp env)
      (demand.interp (env.extendVals args)) := by
  intro tid q
  have evalFirst : evalPath (sourcePath.interp env) = some args[0] :=
    path_zero env ▸ evals 0
  have evalSecond : evalPath (framePath.interp env) = some args[1] :=
    path_one env ▸ evals 1
  have first := (tctx_hasty_val' tid _ args[0] (loan.interp env).ty.own evalFirst).trans
    ((tctx_hasty_val' tid _ args[0] (loan.interp env).ty.own (value_eval args[0])).symm)
  have second := (tctx_hasty_val' tid _ args[1] (allocation.interp env).ty.own evalSecond).trans
    ((tctx_hasty_val' tid _ args[1] (allocation.interp env).ty.own (value_eval args[1])).symm)
  have converted : typeCtx tid (source.interp env) ⊣⊢ typeCtx tid (demand.interp (env.extendVals args)) := by
    rw [demand_at env args]
    exact sep_congr first (sep_congr second .rfl)
  iintro _ _ HL HT
  imodintro
  iframe HL
  iapply converted.mp $$ HT

theorem open_jump_valid : jump.Valid GF :=
  jump_paths original paths List.mem_cons_self (fun env i => Or.inr (can_eval env i)) transfer

private theorem demand_reorder (env : Env GF Scope) (args : Vector Value 2) :
    TypeCtxIncl (external.interp env) (locals.interp env) (demand.interp (env.extendVals args))
      (Resources.interp (env.extendVals args) demand.reverse) :=
  tctx_incl_perm _ _ (List.Perm.swap _ _ [])

theorem reordered_jump_valid : reorderedJump.Valid GF :=
  body_consequence (fun _ => .refl _)
    (continuation_consequence (E := external) (C := []) (D := []) target locals demand.reverse demand
      (fun env => cctx_incl_refl (external.interp env) []) demand_reorder)
    (fun env => tctx_incl_perm (external.interp env) (locals.interp env) (.refl _))
    open_jump_valid

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.JumpExample
