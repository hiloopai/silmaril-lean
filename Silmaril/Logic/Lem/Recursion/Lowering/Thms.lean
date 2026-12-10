module

public import Silmaril.Logic.Lem.Core.Institution.Thms
public import Silmaril.Logic.Lem.Recursion.Lowering.Defs
public import Silmaril.Logic.Lem.Recursion.Partial.Thms
import Silmaril.Proofs.Logic.Lem.Recursion.Clauses
import Silmaril.Proofs.Logic.Lem.Recursion.Lowering

/-! # Recursive equations and conservative extension in the induced HOL models -/

public section

namespace Silmaril.Logic.Lem.Recursion

open Core

variable {I : TypeModel} {n k d : Nat} {F : Fragment} {S : Signature n k} {Γ : Ctx n d} {a b : Ty n}

theorem Rules.pattern_select (r : Rules F S a b) (δ : TyEnv n) (x : Val δ a) :
    (r.select δ x).pattern.eval builtinModel δ (r.select δ x).env = x :=
  Proofs.pattern_select r δ x

theorem Rules.select_mem (r : Rules F S a b) (δ : TyEnv n) (x : Val δ a) :
    (r.select δ x).toClause ∈ r.clauses :=
  Proofs.select_mem r δ x

theorem Rules.select_pattern (r : Rules F S a b) (δ : TyEnv n)
    (c : Clause F S a b) (hc : c ∈ r.clauses) (ρ : Env δ c.ctx) :
    r.select δ (c.pattern.eval builtinModel δ ρ) = ⟨c, ρ⟩ :=
  Proofs.select_pattern r δ c hc ρ

theorem Signature.eval_function (N : Model S.fragment) (δ : TyEnv n) (ρ : Env δ Γ) (i : Fin k) :
    (S.function i).eval N δ ρ = N _ (.fn i) δ :=
  Proofs.eval_function N δ ρ i

theorem Body.eval_lower (N : Model (F.sum S.fragment)) (δ : TyEnv n)
    (t : Body F S Γ b) (ρ : Env δ Γ) :
    t.lower.eval (N.sum builtinModel) δ ρ =
      t.run (N.reduct Hom.left) (S.table (N.reduct Hom.right) δ) ρ :=
  Proofs.eval_lower N δ t ρ

namespace Group

open ToHOL

variable (g : Group F S) (N : Model (F.sum S.fragment)) (δ : TyEnv n)

/-- A common interface for targets that interpret the two typed Core terms. -/
theorem core_equation_iff (i : Fin k) (c : Clause F S (S.dom i) (S.cod i))
    (hc : c ∈ (g.rules i).clauses) (ρ : Env δ c.ctx) :
    let x : Key S δ := ⟨i, c.pattern.eval builtinModel δ ρ⟩
    let f := S.table (N.reduct Hom.right) δ
    (c.lhs i).eval (N.sum builtinModel) δ ρ = c.body.lower.eval (N.sum builtinModel) δ ρ ↔
      g.step (N.reduct Hom.left) f x = f x :=
  Proofs.core_equation_iff N δ g i c hc ρ

/-- Pointwise equation transfer also applies to partial groups. Use
`Completes.guarded` on the right when the argument is in the domain. -/
theorem equation_iff (i : Fin k) (c : Clause F S (S.dom i) (S.cod i))
    (hc : c ∈ (g.rules i).clauses) (ρ : Env δ c.ctx) (free : @HOL.FreeEnv _ (families (target F S) δ)) :
    let x : Key S δ := ⟨i, c.pattern.eval builtinModel δ ρ⟩
    let f := S.table (N.reduct Hom.right) δ
    @HOL.Eval _ _ (families (target F S) δ) (primitives (N.sum builtinModel) δ)
      _ (ctx _ c.ctx) free (env _ δ ρ) (c.equation i).tm .boolTy true ↔
      g.step (N.reduct Hom.left) f x = f x :=
  Proofs.equation_iff N δ g i c hc ρ free

/-- A completion validates each equation on inputs in the termination domain. -/
theorem equation_of_dom (i : Fin k) (c : Clause F S (S.dom i) (S.cod i))
    (hc : c ∈ (g.rules i).clauses) (ρ : Env δ c.ctx) (free : @HOL.FreeEnv _ (families (target F S) δ))
    (hf : g.Completes (N.reduct Hom.left) δ (S.table (N.reduct Hom.right) δ))
    (hx : (g.denote (N.reduct Hom.left) δ ⟨i, c.pattern.eval builtinModel δ ρ⟩).Dom) :
    @HOL.Eval _ _ (families (target F S) δ) (primitives (N.sum builtinModel) δ)
      _ (ctx _ c.ctx) free (env _ δ ρ) (c.equation i).tm .boolTy true :=
  (g.equation_iff N δ i c hc ρ free).mpr (hf.guarded _ hx)

/-- All clauses, environments and type assignments, with no termination hypothesis. -/
theorem valid_iff :
    g.Valid N ↔ ∀ δ, g.Solves (N.reduct Hom.left) (S.table (N.reduct Hom.right) δ) :=
  Proofs.valid_iff N g

variable (M : Model F) (h : ∀ δ, g.Total M δ)

@[simp] theorem reduct_extend : (g.extend M h).reduct Hom.left = M := rfl

/-- Termination constructs a model of the lowered equations over the given old model. -/
theorem extend_valid : g.Valid (g.extend M h) :=
  (g.valid_iff _).mpr fun δ => (h δ).solves

theorem extend_unique (old : N.reduct Hom.left = M) (valid : g.Valid N) : N = g.extend M h :=
  Proofs.extend_unique N g M h old valid

/-- If the group terminates in every model of the old premises, adjoining
its HOL equations preserves and reflects consequence for old sentences. -/
theorem entails_iff (ps : Set (Sentence F)) (q : Sentence F)
    (total : ∀ M : Interpretation F, (∀ p ∈ ps, p.holds M) → ∀ δ, g.Total M.terms δ) :
    Silmaril.Inst.Institution.Entails institution (S := F) ps q ↔
      ∀ N : Interpretation (F.sum S.fragment), g.Valid N.terms →
        (∀ p ∈ ps, (p.map Hom.left).holds N) → (q.map Hom.left).holds N := by
  simp only [Sentence.holds_map]
  exact ⟨fun he N _ hp => he (N.reduct Hom.left) hp,
    fun he M hp => he ⟨M.types, _⟩ (g.extend_valid M.terms (total M hp)) hp⟩

end Group

end Silmaril.Logic.Lem.Recursion
