module

public import Silmaril.Logic.Lem.Recursion.Defs

public section

namespace Silmaril.Logic.Lem.Recursion.Proofs

open Core

variable [TypeModel] {n k : Nat} {F : Fragment} {S : Signature n k} {a b : Ty n}
  (r : Rules F S a b) (δ : TyEnv n)

theorem pattern_select (x : Val δ a) :
    (r.select δ x).pattern.eval builtinModel δ (r.select δ x).env = x := by
  cases r with
  | plain => rfl
  | nat => cases x <;> rfl
  | list => cases x <;> rfl

theorem select_mem (x : Val δ a) : (r.select δ x).toClause ∈ r.clauses := by
  cases r with
  | plain => exact .head _
  | nat => cases x <;> simp [Rules.select, Rules.clauses]
  | list => cases x <;> simp [Rules.select, Rules.clauses]

theorem select_pattern (c : Clause F S a b) (hc : c ∈ r.clauses) (ρ : Env δ c.ctx) :
    r.select δ (c.pattern.eval builtinModel δ ρ) = ⟨c, ρ⟩ := by
  cases r <;> simp only [Rules.clauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  case plain t =>
    subst c
    change Env δ (one _) at ρ
    have h : (emptyEnv δ).push (ρ 0) = ρ := funext (Fin.cases rfl fun i => i.elim0)
    exact congrArg (Frame.mk (.plain t)) h
  case nat z s =>
    rcases hc with rfl | rfl
    · exact congrArg (Frame.mk (.zero z)) (funext fun i => i.elim0)
    · change Env δ (one .nat) at ρ
      have h : (emptyEnv δ).push (ρ 0) = ρ := funext (Fin.cases rfl fun i => i.elim0)
      exact congrArg (Frame.mk (.succ s)) h
  case list z t =>
    rcases hc with rfl | rfl
    · exact congrArg (Frame.mk (.nil z)) (funext fun i => i.elim0)
    · change Env δ ((one _).push (.list _)) at ρ
      have h : ((emptyEnv δ).push (ρ 1)).push (ρ 0) = ρ :=
        funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
      exact congrArg (Frame.mk (.cons t)) h

end Silmaril.Logic.Lem.Recursion.Proofs
