module

public import Silmaril.Logic.Smt.FiniteGuarded.Thms

public section
namespace Silmaril.Logic.Smt.FiniteGuarded.Tests

private def decls : List (String × Ty) := [("middle", .bool)]
private def middle : Term := .var "middle"
private def notMiddle : Term := .app .not (.cons middle .nil)

private def activity (p : Bool) (i : Fin 3) : Bool := if i = 1 then p else true
private def guards (i : Fin 3) : Term := if i = 1 then middle else .bool true

-- The only true edge cells are 0 → 1 and 1 → 2; in particular 0 → 2 is false.
private def edges (a b : Fin 3) : Bool := decide ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2))
private def edgeTerms : TermMatrix 3 := fun a b => .bool (edges a b)
private def reach : Term := warshallTerms (baseTerms guards edgeTerms) 0 2

/-- Both fixtures assert the exact same generated closure term, changing only
whether the middle vertex's activity variable is asserted or negated. -/
def chainScript (enableMiddle : Bool) : Script :=
  ⟨[.declare "middle" .bool, .assert (if enableMiddle then middle else notMiddle),
    .assert reach, .checkSat]⟩

private theorem eval_reach {ρ : Model} {p : Bool} (hp : ρ "middle" = .bool p) :
    reach.eval decls ρ = some (.bool p) := by
  have hg (i : Fin 3) : (guards i).eval decls ρ = some (.bool (activity p i)) := by
    by_cases hi : i = 1 <;> simp [guards, activity, hi, middle, Term.eval, decls, hp]
  have h := eval_warshall (baseTerms guards edgeTerms) (guardedBase (activity p) edges)
    (eval_baseTerms guards edgeTerms (activity p) edges hg (fun _ _ => rfl)) 0 2
  have hc : boolWarshall (guardedBase (activity p) edges) 0 2 = p := by cases p <;> decide
  exact h.trans (congrArg (fun b => some (Val.bool b)) hc)

theorem chain_active_sat : (chainScript true).Sat := by
  let ρ : Model := fun _ => .bool true
  refine ⟨ρ, rfl, ?_⟩
  change ([(middle.eval decls ρ == some (.bool true)),
    (reach.eval decls ρ == some (.bool true))].all id) = true
  rw [eval_reach (ρ := ρ) rfl]
  rfl

theorem chain_inactive_unsat : ¬ (chainScript false).Sat := by
  rintro ⟨ρ, _, h⟩
  have hp : ρ "middle" = .bool false := by
    have hn := List.all_eq_true.mp h notMiddle (by change notMiddle ∈ [notMiddle, reach]; simp)
    change (notMiddle.eval decls ρ == some (.bool true)) = true at hn
    cases hv : ρ "middle" with
    | bool b => cases b <;> simp_all [notMiddle, middle, decls, Term.eval, Args.eval, Op.apply]
    | int _ | bv _ _ => simp [notMiddle, middle, decls, Term.eval, Args.eval, Op.apply, hv] at hn
  have hr := List.all_eq_true.mp h reach (by change reach ∈ [notMiddle, reach]; simp)
  change (reach.eval decls ρ == some (.bool true)) = true at hr
  rw [eval_reach hp] at hr
  contradiction

end Silmaril.Logic.Smt.FiniteGuarded.Tests
