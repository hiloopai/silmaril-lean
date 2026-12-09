module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Context.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortJudgment
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Consequence.Thms

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Iris.BI Lifetime

variable {Γ Δ : List VarSort} {n m : Nat}
variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

theorem Substitution.environment_liftVals (σ : Substitution Γ Δ) (env : Env GF Δ)
    (args : Vector Value n) :
    Substitution.environment (σ.liftVals n) (env.extendVals args) =
      (σ.environment env).extendVals args :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.substitution_environment_liftVals σ env args

theorem Env.resolveVal_subst (env : Env GF Δ) (a : Val Γ) (σ : Substitution Γ Δ) :
    env.resolveVal (a.replace σ) = (σ.environment env).resolveVal a :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.resolve_val_subst a σ env

theorem Substitution.environment_weakenVal (env : Env GF Γ) (result : Value) :
    Substitution.environment Substitution.weakenVal (env.extend (s := .val) result) = env :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.environment_weaken_val env result

theorem Resources.interp_append (left right : Resources Γ) (env : Env GF Γ) :
    (left ++ right).interp env = left.interp env ++ right.interp env :=
  List.map_append

theorem Resources.interp_subst (entries : Resources Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (entries.subst σ).interp env = entries.interp (σ.environment env) :=
  resources_interp_subst entries σ env

theorem Continuation.interp_subst (c : Continuation Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (c.subst σ).interp env = c.interp (σ.environment env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.continuation_subst c σ env

theorem Continuations.interp_subst (C : Continuations Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (C.subst σ).interp env = C.interp (σ.environment env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.continuations_subst C σ env

theorem Code.interp_subst (code : Code Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (code.subst σ).interp env = code.interp (σ.environment env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.code_subst code σ env

theorem closeCaptures_closed (env : Env GF Γ) (captures : List (String × Val Γ))
    (expr : Expr) (scope : List String) (closed : expr.Closed (captures.map Prod.fst ++ scope)) :
    (closeCaptures env captures expr).Closed scope :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.captures_closed env captures expr scope closed

theorem closeCaptures_append (env : Env GF Γ) (first last : List (String × Val Γ)) (body : Expr) :
    closeCaptures env (first ++ last) body = closeCaptures env first (closeCaptures env last body) :=
  List.foldr_append

theorem closeCaptures_reindex (σ : Substitution Γ Δ) (env : Env GF Δ)
    (captures : List (String × Val Γ)) (body : Expr) :
    closeCaptures env (reindexCaptures σ captures) body =
      closeCaptures (σ.environment env) captures body :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.captures_subst env σ captures body

theorem LetTail.interp_closed (tail : LetTail Γ) (env : Env GF Γ) :
    (tail.interp env).Closed (Binder.names [tail.binder]) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.let_tail_closed tail env

theorem Code.closed (code : Code Γ) (env : Env GF Γ) : (code.interp env).Closed [] :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.code_closed code env

theorem BodyJudgment.at_subst (j : BodyJudgment Γ) (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (j.subst σ).at env = j.at (σ.environment env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.body_at_subst j σ env

theorem InstructionJudgment.at_subst (j : InstructionJudgment Γ) (σ : Substitution Γ Δ)
    (env : Env GF Δ) : (j.subst σ).at env = j.at (σ.environment env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.instr_at_subst j σ env

theorem BodyJudgment.Valid.subst {j : BodyJudgment Γ} (valid : j.Valid GF)
    (σ : Substitution Γ Δ) : (j.subst σ).Valid GF :=
  fun env => (j.at_subst σ env).symm ▸ valid (σ.environment env)

theorem InstructionJudgment.Valid.subst {j : InstructionJudgment Γ} (valid : j.Valid GF)
    (σ : Substitution Γ Δ) : (j.subst σ).Valid GF :=
  fun env => (j.at_subst σ env).symm ▸ valid (σ.environment env)

theorem BodyJudgment.Valid.instantiate {j : BodyJudgment Γ} (valid : j.Valid GF) (env : Env GF Γ) :
    ⊢ typedBody (j.external.interp env) (j.localLifetimes.interp env) (j.continuations.interp env)
      (j.input.interp env) (j.code.interp env) :=
  valid env

theorem InstructionJudgment.Valid.instantiate {j : InstructionJudgment Γ} (valid : j.Valid GF)
    (env : Env GF Γ) :
    ⊢ typedInstruction (j.external.interp env) (j.localLifetimes.interp env) (j.input.interp env)
      (j.code.interp env) (fun result => j.output.interp (env.extend (s := .val) result)) :=
  valid env

theorem Env.enterCall_subst (σ : Substitution Γ Δ) (env : Env GF Δ) (selected : Vector Lft m)
    (call : Lft) (ret : Value) (args : Vector Value n) :
    Substitution.environment (σ.liftCall m n) (env.enterCall selected call ret args) =
      (σ.environment env).enterCall selected call ret args :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.enter_call_subst σ env selected call ret args

/-- Substitute ambient variables without changing the selected lifetimes,
call lifetime, return continuation or actual argument vector. -/
theorem BodyJudgment.callAt_subst (j : BodyJudgment (CallScope Γ m n)) (σ : Substitution Γ Δ)
    (env : Env GF Δ) (selected : Vector Lft m) (call : Lft) (ret : Value) (args : Vector Value n) :
    (j.subst (σ.liftCall m n)).callAt env selected call ret args =
      j.callAt (σ.environment env) selected call ret args := by
  rw [BodyJudgment.callAt, BodyJudgment.at_subst, Env.enterCall_subst, BodyJudgment.callAt]

/-- The open F-jump rule from [appendix p. 12](https://plv.mpi-sws.org/rustbelt/popl18/appendix.pdf#page=12).
Instantiate the target's demand with the ordered value vector of the jump. -/
theorem jump_values {E : Edges Γ} {C : Continuations Γ} {T : Resources Γ}
    (target : Continuation Γ) (values : Vector (Val Γ) target.arity) (member : target ∈ C)
    (transfer : ∀ env : Env GF Γ,
      TypeCtxIncl (E.interp env) (target.entry.interp env) (T.interp env)
        (target.demand.interp (env.extendVals (values.map env.resolveVal)))) :
    (BodyJudgment.mk E target.entry C T (.jump target.target (values.map Path.root))).Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.jump_values target values member transfer

/-- Evaluate the actual paths before jumping. The transfer premise sees
the evaluated vector at the target's full entry lifetime context. -/
theorem jump_paths {E : Edges Γ} {C : Continuations Γ} {T : Resources Γ}
    (target : Continuation Γ) (paths : Vector (Path Γ) target.arity) (member : target ∈ C)
    (known : ∀ (env : Env GF Γ) (i : Fin target.arity),
      let path := (paths.map (Path.interp env))[i.val]
      (∃ v, evalPath path = some v) ∨ (∃ own, .hasty path own ∈ T.interp env))
    (transfer : ∀ (env : Env GF Γ) (args : Vector Value target.arity),
      (∀ i : Fin target.arity, evalPath ((paths.map (Path.interp env))[i.val]) = some args[i.val]) →
      TypeCtxIncl (E.interp env) (target.entry.interp env) (T.interp env)
        (target.demand.interp (env.extendVals args))) :
    (BodyJudgment.mk E target.entry C T (.jump target.target paths)).Valid GF :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.jump_paths target paths member known transfer

/-- Frozen continuation-context consequence at every valuation and actual
argument vector. The offered demand converts to the expected demand. -/
theorem continuation_consequence {E : Edges Γ} {C D : Continuations Γ}
    (target : Val Γ) (entry : LocalLifetimes Γ) (expected offered : Resources (vals Γ n))
    (tail : ∀ env : Env GF Γ, ContCtxIncl (E.interp env) (C.interp env) (D.interp env))
    (inputs : ∀ (env : Env GF Γ) (args : Vector Value n),
      TypeCtxIncl (E.interp env) (entry.interp env)
        (offered.interp (env.extendVals args)) (expected.interp (env.extendVals args))) :
    ∀ env : Env GF Γ, ContCtxIncl (E.interp env)
      (Continuations.interp (⟨target, entry, n, expected⟩ :: C) env)
      (Continuations.interp (⟨target, entry, n, offered⟩ :: D) env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.continuation_consequence target entry expected offered tail inputs

/-- Open F-consequence preserves the original local permutation and
contravariant continuation and resource premises. -/
theorem body_consequence {E : Edges Γ} {L L' : LocalLifetimes Γ} {C C' : Continuations Γ}
    {T T' : Resources Γ} {code : Code Γ}
    (lifetimes : ∀ env : Env GF Γ, (L.interp env).Perm (L'.interp env))
    (continuations : ∀ env : Env GF Γ, ContCtxIncl (E.interp env) (C.interp env) (C'.interp env))
    (resources : ∀ env : Env GF Γ, TypeCtxIncl (E.interp env) (L.interp env) (T.interp env) (T'.interp env))
    (body : (BodyJudgment.mk E L' C' T' code).Valid GF) :
    (BodyJudgment.mk E L C T code).Valid GF :=
  fun env => (body env).trans (type_consequence _ (lifetimes env)
    (continuations env) (resources env) (code.interp env))

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
