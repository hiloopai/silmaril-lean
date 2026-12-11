module

public import Silmaril.Logic.Lem.Recursion.Lowering.Defs
public import Silmaril.Logic.Lem.Recursion.Partial.Thms
import Silmaril.Proofs.Logic.Lem.Recursion.Clauses

public section

namespace Silmaril.Logic.Lem.Recursion.Proofs

open Core

variable {I : TypeModel} {n k d : Nat} {F : Fragment} {S : Signature n k} {Γ : Ctx n d} {a b : Ty n}

theorem eval_function (N : Model S.fragment) (δ : TyEnv n) (ρ : Env δ Γ) (i : Fin k) :
    (S.function i).eval N δ ρ = N _ (.fn i) δ :=
  eq_of_heq (Ref.eval_term _ _ N δ ρ)

variable (N : Model (F.sum S.fragment)) (δ : TyEnv n)

theorem eval_lower (t : Body F S Γ b) (ρ : Env δ Γ) :
    t.lower.eval (N.sum builtinModel) δ ρ =
      t.run (N.reduct Hom.left) (S.table (N.reduct Hom.right) δ) ρ := by
  induction t with
  | ret t => simp only [Body.lower, Term.eval_map]; rfl
  | branch p yes no hy hn =>
    simp only [Body.lower, Term.eval, Term.eval_map, hy, hn]
    rfl
  | call i arg next ih =>
    simp only [Body.lower, Term.eval_letIn, Term.eval, Term.eval_map, eval_function, ih]
    rfl

theorem eval_lhs (i : Fin k) (c : Clause F S (S.dom i) (S.cod i)) (ρ : Env δ c.ctx) :
    (c.lhs i).eval (N.sum builtinModel) δ ρ =
      S.table (N.reduct Hom.right) δ ⟨i, c.pattern.eval builtinModel δ ρ⟩ := by
  simp only [Clause.lhs, Term.eval, Term.eval_map, eval_function]
  rfl

open ToHOL

variable (g : Group F S)

theorem core_equation_iff (i : Fin k) (c : Clause F S (S.dom i) (S.cod i))
    (hc : c ∈ (g.rules i).clauses) (ρ : Env δ c.ctx) :
    let x : Key S δ := ⟨i, c.pattern.eval builtinModel δ ρ⟩
    let f := S.table (N.reduct Hom.right) δ
    (c.lhs i).eval (N.sum builtinModel) δ ρ = c.body.lower.eval (N.sum builtinModel) δ ρ ↔
      g.step (N.reduct Hom.left) f x = f x := by
  dsimp only
  unfold Group.step Group.frame
  rw [select_pattern _ δ c hc ρ]
  change _ ↔ c.body.run _ _ ρ = _
  rw [← eval_lower N, ← eval_lhs N]
  exact eq_comm

theorem equation_iff (i : Fin k) (c : Clause F S (S.dom i) (S.cod i))
    (hc : c ∈ (g.rules i).clauses) (ρ : Env δ c.ctx) (free : @HOL.FreeEnv _ (families (target F S) δ)) :
    let x : Key S δ := ⟨i, c.pattern.eval builtinModel δ ρ⟩
    let f := S.table (N.reduct Hom.right) δ
    @HOL.Eval _ _ (families (target F S) δ) (primitives (N.sum builtinModel) δ)
      _ (ctx _ c.ctx) free (env _ δ ρ) (c.equation i).tm .boolTy true ↔
      g.step (N.reduct Hom.left) f x = f x := by
  let _ := families (target F S) δ
  let _ := primitives (N.sum builtinModel) δ
  dsimp only
  refine Iff.trans ?_ (core_equation_iff N δ g i c hc ρ)
  constructor
  · intro h
    obtain ⟨l, r, hl, hr, e⟩ := HOL.Eval.eq_true_inv h
    rw [(eval_iff _ δ free (c.lhs i) ρ l).mp hl, (eval_iff _ δ free c.body.lower ρ r).mp hr] at e
    simpa only [encode, cast_inj] using e
  · intro h
    exact .eqTrue (kinded _ _) ((eval_iff _ δ free (c.lhs i) ρ _).mpr rfl)
      ((eval_iff _ δ free c.body.lower ρ _).mpr rfl) (congrArg (encode _ δ _) h)

theorem valid_iff : g.Valid N ↔ ∀ δ, g.Solves (N.reduct Hom.left) (S.table (N.reduct Hom.right) δ) := by
  constructor
  · intro h δ
    let _ := families (target F S) δ
    funext ⟨i, x⟩
    let fr := (g.rules i).select δ x
    have hc := select_mem (g.rules i) δ x
    have e := (equation_iff N δ g i fr.toClause hc fr.env HOL.defaultFreeEnv).mp
      (h δ i _ hc _ _ (by simp [HOL.HypsTrue]))
    rw [← pattern_select (g.rules i) δ x]
    exact e
  · intro h δ i c hc free ν _
    let ρ : Env δ c.ctx := fun j => cast (denoteTy_ty _ δ (c.ctx j)) (ν j _ rfl)
    have e : env (target F S) δ ρ = ν := by
      funext j A hj
      subst A
      simp [env, encode, ctx, ρ]
    rw [← e]
    exact (equation_iff N δ g i c hc ρ free).mpr (congrFun (h δ) _)

theorem extend_unique (M : Model F) (h : ∀ δ, g.Total M δ)
    (old : N.reduct Hom.left = M) (valid : g.Valid N) : N = g.extend M h := by
  have solves := (valid_iff N g).mp valid
  rw [old] at solves
  funext s c δ
  cases c with
  | inl c => exact congrFun (congrFun (congrFun old s) c) δ
  | inr c =>
    cases c with
    | fn i =>
      have e := (h δ).solves_iff.mp (solves δ)
      exact funext fun x => congrFun e ⟨i, x⟩

end Silmaril.Logic.Lem.Recursion.Proofs
