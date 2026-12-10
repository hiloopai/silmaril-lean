module

public import Silmaril.Logic.Lem.Pattern.Resolver.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Resolver

/-! # Correspondence between checked clauses and parsed arms -/

public section

namespace Silmaril.Logic.Lem.Pattern.Resolver

open Core

variable [TypeModel] [Observations] {F : Fragment} {M : Model F} {n : Nat} {R : Resolver M n}
  {l : Locals n} {a r : Ty n} {body : Body F r}
  {rows : List (Surface.Pattern × Surface.Expr)} {cs : List (Clause M l a r)}

/-- Resolution keeps the order and checks each body in exactly its own pattern scope. -/
theorem arms_spec (h : R.arms l a r body rows = .ok cs) :
    rows.length = cs.length ∧ ∀ (i : Nat) c, cs[i]? = some c →
      ∃ src rhs, rows[i]? = some (src, rhs) ∧ R.resolve l src a = .ok ⟨c.pat, c.linear⟩ ∧
        body (c.pat.scope l) rhs = .ok c.body :=
  Proofs.arms_spec h

/-- A partial result identifies the original row, its bindings, and failure of every earlier row. -/
theorem winner (h : R.arms l a r body rows = .ok cs) (δ : TyEnv n) (ρ : Env δ l.ctx)
    (u : Term F l.ctx a) (fallback : Term F l.ctx r) {y : Val δ r}
    (hy : (compile R.data u fallback cs).run M δ ρ = some y) :
    ∃ i : Nat, ∃ c src rhs σ, cs[i]? = some c ∧ rows[i]? = some (src, rhs) ∧
      R.resolve l src a = .ok ⟨c.pat, c.linear⟩ ∧ body (c.pat.scope l) rhs = .ok c.body ∧
      c.pat.Matches δ (u.eval M δ ρ) l ρ σ ∧ c.body.eval M δ σ = y ∧
      ∀ j < i, ∀ e, cs[j]? = some e → ¬ ∃ τ, e.pat.Matches δ (u.eval M δ ρ) l ρ τ := by
  obtain ⟨i, hi⟩ := (compile_iff R.data δ ρ u fallback).mp hy
  obtain ⟨⟨c, σ, hc, hm, he⟩, hs⟩ := First.spec δ hi
  obtain ⟨src, rhs, e, hp, hb⟩ := (arms_spec h).2 i c hc
  exact ⟨i, c, src, rhs, σ, hc, e, hp, hb, hm, he, hs⟩

end Silmaril.Logic.Lem.Pattern.Resolver
