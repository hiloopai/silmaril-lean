module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Thms

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
open Iris Iris.BI

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem let_tail_result (tail : LetTail Γ) (env : Env GF Γ) (result : Value) :
    tail.code.interp (env.extend (s := .val) result) =
      Expr.substBinder tail.binder result.toExpr (tail.interp env) := by
  let extended := env.extend (s := .val) result
  change closeCaptures extended
    (LetTail.boundCapture tail.binder ++ reindexCaptures Substitution.weakenVal tail.captures) tail.body = _
  rw [closeCaptures_append, closeCaptures_reindex, Substitution.environment_weakenVal env result]
  cases tail.binder <;> rfl

theorem let_result_extract (instr : InstructionJudgment Γ) (tail : LetTail Γ)
    (C : Continuations Γ) (input frame : Resources Γ)
    (checked : instr.Valid GF) (body : (tail.judgment instr C frame).Valid GF)
    (extract : ∀ env : Env GF Γ, TypeCtxExtractCtx (instr.external.interp env) (instr.localLifetimes.interp env)
      (instr.input.interp env) (input.interp env) (frame.interp env)) :
    (instr.letBody tail C input).Valid GF := by
  intro env
  let E := instr.external.interp env
  let L := instr.localLifetimes.interp env
  change ⊢ typedBody E L (C.interp env) (input.interp env)
    (.letIn tail.binder (instr.code.interp env) (tail.interp env))
  iapply type_let E L (C.interp env) (input.interp env) (frame.interp env) (instr.input.interp env)
    (fun result => instr.output.interp (env.extend (s := .val) result))
    tail.binder (instr.code.interp env) (tail.interp env)
    (tail.interp_closed env) (checked.instantiate env) (extract env) $$ []
  iintro %result
  change ⊢ typedBody E L (C.interp env)
    (instr.output.interp (env.extend (s := .val) result) ++ frame.interp env)
    (Expr.substBinder tail.binder result.toExpr (tail.interp env))
  have typed := body.instantiate (env.extend (s := .val) result)
  simpa only [E, L, LetTail.judgment, Edges.interp_subst, LocalLifetimes.interp_subst, Continuations.interp_subst,
    Resources.interp_append, Resources.interp_subst, Substitution.environment_weakenVal, let_tail_result] using typed

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
