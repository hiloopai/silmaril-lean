module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Let.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Let.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort
open Iris Iris.BI

variable {Γ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem layout_let_at (instr : LayoutInstructionJudgment Γ) (tail : LetTail Γ)
    (C : LayoutContinuations Γ) (input frame : LayoutResources Γ)
    (code : LayoutCode (.val :: Γ)) (env : Env GF Γ)
    (checked : ⊢ instr.at env)
    (body : ∀ result, ⊢ (instr.tailJudgment C frame code).at (env.extend (s := .val) result))
    (tailCode : ∀ result, code.interp (env.extend (s := .val) result) =
      tail.code.interp (env.extend (s := .val) result))
    (extract : TypeCtxExtractCtx (instr.external.interp env) (instr.localLifetimes.interp env)
      (instr.input.interp env) (input.interp env) (frame.interp env)) :
    ⊢ (instr.letBody tail C input).at env := by
  let E := instr.external.interp env
  let L := instr.localLifetimes.interp env
  change ⊢ typedBody E L (C.interp env) (input.interp env)
    (.letIn tail.binder (instr.code.interp env) (tail.interp env))
  iapply type_let E L (C.interp env) (input.interp env) (frame.interp env) (instr.input.interp env)
    (fun result => instr.output.interp (env.extend (s := .val) result))
    tail.binder (instr.code.interp env) (tail.interp env)
    (tail.interp_closed env) checked extract $$ []
  iintro %result
  change ⊢ typedBody E L (C.interp env)
    (instr.output.interp (env.extend (s := .val) result) ++ frame.interp env)
    (Expr.substBinder tail.binder result.toExpr (tail.interp env))
  have typed := body result
  change ⊢ typedBody _ _ _
    ((instr.output ++ frame.subst Substitution.weakenVal).interp (env.extend (s := .val) result))
    (code.interp (env.extend (s := .val) result)) at typed
  rw [tailCode result, LetTail.interp_result] at typed
  have append (T U : LayoutResources (.val :: Γ)) :
      (T ++ U).interp (env.extend (s := .val) result) =
        T.interp (env.extend (s := .val) result) ++ U.interp (env.extend (s := .val) result) :=
    List.map_append
  simpa only [LayoutInstructionJudgment.tailJudgment, Edges.interp_subst, LocalLifetimes.interp_subst,
    LayoutContinuations.interp, List.map_map, Function.comp_def, LayoutContinuation.interp_subst,
    append, LayoutResources.interp_subst, Substitution.environment_weakenVal] using typed

theorem layout_let_extract (instr : LayoutInstructionJudgment Γ) (tail : LetTail Γ)
    (C : LayoutContinuations Γ) (input frame : LayoutResources Γ)
    (checked : instr.Valid GF) (body : (tail.layoutJudgment instr C frame).Valid GF)
    (extract : ∀ env : Env GF Γ,
      TypeCtxExtractCtx (instr.external.interp env) (instr.localLifetimes.interp env)
        (instr.input.interp env) (input.interp env) (frame.interp env)) :
    (instr.letBody tail C input).Valid GF :=
  fun env => layout_let_at instr tail C input frame (.plain tail.code) env (checked env)
    (fun result => body.instantiate (env.extend (s := .val) result)) (fun _ => rfl) (extract env)

theorem layout_let_captures_extract_at (instr : LayoutInstructionJudgment Γ) (tail : LayoutLetTail Γ)
    (C : LayoutContinuations Γ) (input frame : LayoutResources Γ) (code : LayoutCode (.val :: Γ))
    (env : Env GF Γ) (checked : ⊢ instr.at env)
    (body : ∀ result, ⊢ (instr.tailJudgment C frame code).at (env.extend (s := .val) result))
    (tailCode : ∀ result, code.interp (env.extend (s := .val) result) =
      (tail.resolve env).code.interp (env.extend (s := .val) result))
    (extract : TypeCtxExtractCtx (instr.external.interp env) (instr.localLifetimes.interp env)
      (instr.input.interp env) (input.interp env) (frame.interp env)) :
    ⊢ (instr.letLayoutBody tail C input).at env :=
  layout_let_at instr (tail.resolve env) C input frame code env checked body tailCode extract

theorem layout_let_captures_extract (instr : LayoutInstructionJudgment Γ) (tail : LayoutLetTail Γ)
    (C : LayoutContinuations Γ) (input frame : LayoutResources Γ) (code : LayoutCode (.val :: Γ))
    (checked : instr.Valid GF) (body : (instr.tailJudgment C frame code).Valid GF)
    (tailCode : ∀ (env : Env GF Γ) result, code.interp (env.extend (s := .val) result) =
      (tail.resolve env).code.interp (env.extend (s := .val) result))
    (extract : ∀ env : Env GF Γ,
      TypeCtxExtractCtx (instr.external.interp env) (instr.localLifetimes.interp env)
        (instr.input.interp env) (input.interp env) (frame.interp env)) :
    (instr.letLayoutBody tail C input).Valid GF :=
  fun env => layout_let_captures_extract_at instr tail C input frame code env (checked env)
    (fun result => body.instantiate (env.extend (s := .val) result)) (tailCode env) (extract env)

theorem layout_let_captures (instr : LayoutInstructionJudgment Γ) (tail : LayoutLetTail Γ)
    (C : LayoutContinuations Γ) (input frame : LayoutResources Γ) (code : LayoutCode (.val :: Γ))
    (checked : instr.Valid GF) (body : (instr.tailJudgment C frame code).Valid GF)
    (tailCode : ∀ (env : Env GF Γ) result, code.interp (env.extend (s := .val) result) =
      (tail.resolve env).code.interp (env.extend (s := .val) result))
    (extract : input.Perm (instr.input ++ frame)) :
    (instr.letLayoutBody tail C input).Valid GF :=
  layout_let_captures_extract instr tail C input frame code checked body tailCode fun env =>
    tctx_extract_ctx_perm _ _ (by
      simpa only [LayoutResources.interp, List.map_append] using extract.map (LayoutResource.interp env))

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
