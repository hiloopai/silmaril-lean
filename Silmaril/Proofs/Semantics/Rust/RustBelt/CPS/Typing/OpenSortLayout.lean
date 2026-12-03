module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OpenSort
open Iris Iris.BI

variable {Γ Δ : List VarSort}
variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem layout_width_subst (width : LayoutWidth Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (width.subst σ).interp env = width.interp (σ.environment env) := by
  induction width with
  | cells => rfl
  | sizeOf ty => simp only [LayoutWidth.subst, LayoutWidth.interp, Ty.interp_subst]
  | add a b ihA ihB => simp only [LayoutWidth.subst, LayoutWidth.interp, ihA, ihB]
  | sub a b ihA ihB => simp only [LayoutWidth.subst, LayoutWidth.interp, ihA, ihB]

private theorem layout_path_subst (path : LayoutPath Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (path.subst σ).interp env = path.interp (σ.environment env) := by
  rcases path with ⟨p, offset⟩
  cases offset <;> simp [LayoutPath.subst, LayoutPath.interp, Path.interp_subst, layout_width_subst]

private theorem layout_contents_subst (contents : LayoutContents Γ) (σ : Substitution Γ Δ)
    (env : Env GF Δ) :
    (contents.subst σ).interp env = contents.interp (σ.environment env) := by
  cases contents with
  | typed ty => simp only [LayoutContents.subst, LayoutContents.interp, Ty.interp_subst]
  | uninit width => simp only [LayoutContents.subst, LayoutContents.interp, layout_width_subst]

mutual
  theorem layout_type_subst (ty : LayoutType Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
      (ty.subst σ).interp env = ty.interp (σ.environment env) := by
    cases ty with
    | plain ty => simp only [LayoutType.subst, LayoutType.interp, Ty.interp_subst]
    | owned allocation ty =>
      simp only [LayoutType.subst, LayoutType.interp, layout_width_subst, layout_type_subst ty σ env]
    | unique κ ty =>
      simp only [LayoutType.subst, LayoutType.interp, LftTerm.interp_subst, layout_type_subst ty σ env]
    | shared κ ty =>
      simp only [LayoutType.subst, LayoutType.interp, LftTerm.interp_subst, layout_type_subst ty σ env]
    | product fields =>
      simp only [LayoutType.subst, LayoutType.interp, layout_types_subst fields σ env]
  termination_by structural ty

  theorem layout_types_subst (fields : LayoutTypes Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
      (fields.subst σ).interp env = fields.interp (σ.environment env) := by
    cases fields with
    | nil => rfl
    | cons ty fields =>
      simp only [LayoutTypes.subst, LayoutTypes.interp, layout_type_subst ty σ env, layout_types_subst fields σ env]
  termination_by structural fields
end

theorem layout_resource_subst (entry : LayoutResource Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (entry.subst σ).interp env = entry.interp (σ.environment env) := by
  cases entry with
  | plain entry => exact Resource.interp_subst entry σ env
  | hasty path ty => simp only [LayoutResource.subst, LayoutResource.interp,
      layout_path_subst, Ty.interp_subst]
  | hastyLayout path ty => simp only [LayoutResource.subst, LayoutResource.interp,
      layout_path_subst, layout_type_subst]
  | blockedLayout path κ ty => simp only [LayoutResource.subst, LayoutResource.interp,
      layout_path_subst, LftTerm.interp_subst, layout_type_subst]
  | owned path allocation contents =>
    simp only [LayoutResource.subst, LayoutResource.interp, layout_path_subst,
      layout_width_subst, layout_contents_subst]

theorem layout_resources_subst (T : LayoutResources Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (T.subst σ).interp env = T.interp (σ.environment env) := by
  simp only [LayoutResources.interp, LayoutResources.subst, List.map_map, Function.comp_def, layout_resource_subst]

theorem layout_continuation_subst (k : LayoutContinuation Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (k.subst σ).interp env = k.interp (σ.environment env) := by
  simp only [LayoutContinuation.subst, LayoutContinuation.interp, Env.resolveVal_subst,
    LocalLifetimes.interp_subst, layout_resources_subst, Substitution.environment_liftVals]

private theorem layout_let_tail_captures_subst (tail : LayoutLetTail Γ) (σ : Substitution Γ Δ)
    (env : Env GF Δ) :
    ((tail.subst σ).resolve env).captures =
      reindexCaptures σ (tail.resolve (σ.environment env)).captures := by
  simp only [LayoutLetTail.resolve, LayoutLetTail.subst, reindexCaptures, List.map_map, Function.comp_def]
  apply List.map_congr_left
  rintro ⟨name, value | width⟩ _
  · rfl
  · simp [Sum.map, Atom.replace, layout_width_subst]

theorem layout_code_subst (code : LayoutCode Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (code.subst σ).interp env = code.interp (σ.environment env) := by
  induction code with
  | plain code => exact code.interp_subst σ env
  | readOne address => exact congrArg (Expr.read .na1) (layout_path_subst address σ env)
  | assignOne dst rhs => simp only [LayoutCode.subst, LayoutCode.interp, layout_path_subst]
  | memcpy dst width src =>
    simp only [LayoutCode.subst, LayoutCode.interp, layout_path_subst, layout_width_subst]
  | sumUnit tag dst => simp only [LayoutCode.subst, LayoutCode.interp, layout_path_subst]
  | sumAssign tag dst src => simp only [LayoutCode.subst, LayoutCode.interp, layout_path_subst]
  | sumMemcpy tag dst width src =>
    simp only [LayoutCode.subst, LayoutCode.interp, layout_path_subst, layout_width_subst]
  | new width => simp only [LayoutCode.subst, LayoutCode.interp, layout_width_subst]
  | delete width addr =>
    simp only [LayoutCode.subst, LayoutCode.interp, layout_width_subst, layout_path_subst]
  | call callee args target =>
    simp only [LayoutCode.subst, LayoutCode.interp, layout_path_subst, Vector.toList_map,
      List.map_map, Function.comp_def, Env.resolveVal_subst]
  | letIn rhs tail ih =>
    simp only [LayoutCode.subst, LayoutCode.interp, LetTail.subst, LetTail.interp,
      closeCaptures_reindex, ih]
  | letLayout rhs tail ih =>
    simp only [LayoutCode.subst, LayoutCode.interp, LetTail.interp,
      layout_let_tail_captures_subst, closeCaptures_reindex, ih]
    rfl

  | newLifetime body ih => simp only [LayoutCode.subst, LayoutCode.interp, ih]
  | endLifetime body ih => simp only [LayoutCode.subst, LayoutCode.interp, ih]

private theorem path_closed (path : Path Γ) (env : Env GF Γ) : (path.interp env).Closed [] := by
  induction path with
  | root value => exact (env.resolveVal value).closed
  | offset path offset ih => simpa only [Path.interp, Expr.Closed, Expr.isClosed, Bool.and_true] using ih

private theorem layout_path_closed (path : LayoutPath Γ) (env : Env GF Γ) : (path.interp env).Closed [] := by
  rcases path with ⟨base, offset⟩
  cases offset with
  | none => exact path_closed base env
  | some width =>
    simpa only [LayoutPath.interp, Expr.Closed, Expr.isClosed, Bool.and_true] using path_closed base env

private theorem let_closed {binder : Binder} {rhs body : Expr}
    (left : rhs.Closed []) (right : body.Closed (Binder.names [binder])) :
    (.letIn binder rhs body : Expr).Closed [] := by
  change (body.isClosed (Binder.names [binder] ++ []) && (rhs.isClosed [] && true)) = true
  rw [List.append_nil, right, left]
  rfl

theorem layout_code_closed (code : LayoutCode Γ) (env : Env GF Γ) : (code.interp env).Closed [] := by
  induction code with
  | plain code => exact code.closed env
  | readOne path => exact layout_path_closed path env
  | assignOne dst rhs =>
    simp only [LayoutCode.interp, Expr.Closed, Expr.isClosed,
      layout_path_closed dst env, layout_path_closed rhs env, Bool.and_true]
  | memcpy dst width src =>
    simp only [LayoutCode.interp, memcpyExpr, Expr.Closed, Expr.isClosed, Expr.areClosed,
      memcpyFn.closed, layout_path_closed dst env, layout_path_closed src env, Bool.and_true]
  | sumUnit tag dst =>
    simpa only [LayoutCode.interp, sumUnitExpr, Expr.Closed, Expr.isClosed, Bool.and_true] using layout_path_closed dst env
  | sumAssign tag dst rhs =>
    apply let_closed
    · simpa only [sumUnitExpr, Expr.Closed, Expr.isClosed, Bool.and_true] using layout_path_closed dst env
    · change (Expr.write .na1 (sumPayloadPath (dst.interp env)) (rhs.interp env)).Closed []
      simp only [sumPayloadPath, Expr.Closed, Expr.isClosed,
        layout_path_closed dst env, layout_path_closed rhs env, Bool.and_true]
  | sumMemcpy tag dst width src =>
    apply let_closed
    · simpa only [sumUnitExpr, Expr.Closed, Expr.isClosed, Bool.and_true] using layout_path_closed dst env
    · change (memcpyExpr (sumPayloadPath (dst.interp env))
        (.lit (.int (width.interp env : Int))) (src.interp env)).Closed []
      simp only [sumPayloadPath, memcpyExpr, Expr.Closed, Expr.isClosed, Expr.areClosed,
        memcpyFn.closed, layout_path_closed dst env, layout_path_closed src env, Bool.and_true]
  | new width =>
    simp only [LayoutCode.interp, newExpr, Expr.Closed, Expr.isClosed, Expr.areClosed, newFn.closed, Bool.and_true]
  | delete width path =>
    simp only [LayoutCode.interp, deleteExpr, Expr.Closed, Expr.isClosed, Expr.areClosed,
      deleteFn.closed, layout_path_closed path env, Bool.and_true]
  | call callee args target =>
    have paths (xs : List (LayoutPath Γ)) :
        Expr.areClosed [] (xs.map (LayoutPath.interp env)) = true := by
      induction xs with
      | nil => rfl
      | cons path xs ih =>
        simp only [List.map_cons, Expr.areClosed, layout_path_closed path env, ih, Bool.and_true]
    simp only [LayoutCode.interp, callPaths, Expr.Closed, Expr.isClosed, Expr.areClosed,
      layout_path_closed callee env, (endCallCont (env.resolveVal target)).closed, paths, Bool.and_true]
  | letIn rhs tail ih => exact let_closed ih (tail.interp_closed env)
  | letLayout rhs tail ih => exact let_closed ih ((tail.resolve env).interp_closed env)
  | newLifetime body ih => exact let_closed rfl ih
  | endLifetime body ih => exact let_closed rfl ih

theorem layout_body_input (body : LayoutBodyJudgment Γ) (input : LayoutResources Γ)
    (incl : ∀ env : Env GF Γ, TypeCtxIncl (body.external.interp env) (body.localLifetimes.interp env)
      (input.interp env) (body.input.interp env)) (valid : body.Valid GF) :
    ({body with input}).Valid GF :=
  fun env => (valid env).trans (typed_body_tctx_incl _ _ _ (incl env) _)

theorem layout_body_subst (body : LayoutBodyJudgment Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (body.subst σ).at env = body.at (σ.environment env) := by
  simp only [LayoutBodyJudgment.at, LayoutBodyJudgment.subst, Edges.interp_subst,
    LocalLifetimes.interp_subst, LayoutContinuations.interp, List.map_map, Function.comp_def,
    layout_continuation_subst, layout_resources_subst, layout_code_subst]

theorem layout_instruction_subst (instr : LayoutInstructionJudgment Γ) (σ : Substitution Γ Δ)
    (env : Env GF Δ) :
    (instr.subst σ).at env = instr.at (σ.environment env) := by
  simp only [LayoutInstructionJudgment.at, LayoutInstructionJudgment.subst, Edges.interp_subst,
    LocalLifetimes.interp_subst, layout_resources_subst, layout_code_subst]
  congr 1
  funext result
  exact congrArg (fun extended => instr.output.interp extended)
    (Substitution.environment_lift (b := .val) σ env result)

theorem layout_jump_values {E : Edges Γ} {C : LayoutContinuations Γ} {T : LayoutResources Γ}
    (target : LayoutContinuation Γ) (values : Vector (Val Γ) target.arity) (member : target ∈ C)
    (transfer : ∀ env : Env GF Γ,
      TypeCtxIncl (E.interp env) (target.entry.interp env) (T.interp env)
        (target.demand.interp (env.extendVals (values.map env.resolveVal)))) :
    (LayoutBodyJudgment.mk E target.entry C T (.jump target.target (values.map Path.root))).Valid GF := by
  intro env
  let args := values.map env.resolveVal
  let K := target.interp env
  have checked := typed_body_jump (E.interp env) (C.interp env) K args
    (List.mem_map.mpr ⟨target, member, rfl⟩)
  have paths : (values.map Path.root).toList.map (Path.interp env) = args.toList.map Value.toExpr := by
    simp only [args, Vector.toList_map, List.map_map, Function.comp_def, Path.interp, Env.resolveVal]
    rfl
  change ⊢ typedBody _ _ _ _ (.app _ ((values.map Path.root).toList.map (Path.interp env)))
  rw [paths]
  exact checked.trans (typed_body_tctx_incl _ _ _ (transfer env) _)

theorem layout_path_hasty_interp (path : LayoutPath Γ) (ty : Ty Γ) (env : Env GF Γ) :
    (path.hasty ty).interp env = .hasty (path.interp env) (ty.interp env).ty.own := by
  rcases path with ⟨base, offset⟩
  cases offset <;> rfl

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
