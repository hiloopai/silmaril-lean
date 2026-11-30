module

public import Silmaril.Logic.Milawa.Defs

public section

namespace Silmaril.Milawa.Proofs

mutual
  theorem eval_substitute (interpret : Interpretation) (env : Valuation)
      (sigma : Substitution) (term : Term) :
      (term.substitute sigma).eval interpret env =
        term.eval interpret (fun name => ((sigma.lookup name).getD (.var name)).eval interpret env) := by
    cases term with
    | var => rfl
    | quote => rfl
    | call name args =>
      simp only [Term.substitute, Term.eval, evalArgs_substitute interpret env sigma args]

  theorem evalArgs_substitute (interpret : Interpretation) (env : Valuation)
      (sigma : Substitution) (args : Arguments) :
      Term.evalArgs interpret env (Term.substituteArgs sigma args) =
        Term.evalArgs interpret (fun name => ((sigma.lookup name).getD (.var name)).eval interpret env)
          args := by
    cases args with
    | nil => rfl
    | cons head tail =>
      simp only [Term.substituteArgs, Term.evalArgs, eval_substitute interpret env sigma head,
        evalArgs_substitute interpret env sigma tail]
end

theorem holds_substitute (interpret : Interpretation) (env : Valuation)
    (sigma : Substitution) (formula : Formula) :
    (formula.substitute sigma).holds interpret env ↔
      formula.holds interpret (fun name => ((sigma.lookup name).getD (.var name)).eval interpret env) := by
  induction formula <;> simp_all only [Formula.substitute, Formula.holds, eval_substitute]

theorem checkStep_sound {interpret : Interpretation} {ctx : Context}
    (valid : ctx.Valid interpret) {method : Method} {result : Formula}
    {premises : List Formula} {extras : Option Substitution}
    (accepted : checkStep ctx method result premises extras = true)
    (proved : ∀ f ∈ premises, f.Valid interpret) : result.Valid interpret := by
  simp only [checkStep, Bool.and_eq_true] at accepted
  obtain ⟨_, ok⟩ := accepted
  split at ok
  · exact valid.1 _ (of_decide_eq_true ok)
  · exact valid.2 _ (of_decide_eq_true ok)
  · simp only [decide_eq_true_eq] at ok
    subst_vars
    exact fun _ => (Classical.em _).symm
  · simp only [decide_eq_true_eq] at ok
    subst_vars
    exact fun env => Or.inr (proved _ List.mem_cons_self env)
  · obtain ⟨rfl, rfl⟩ := of_decide_eq_true ok
    intro env
    exact Or.elim (proved _ List.mem_cons_self env) id id
  · obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true ok
    intro env
    rcases proved _ List.mem_cons_self env with h | (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true ok
    intro env
    have left := proved _ List.mem_cons_self env
    have right := proved _ (List.mem_cons_of_mem _ List.mem_cons_self) env
    rcases left with a | b
    · exact Or.inr (right.resolve_left (fun na => na a))
    · exact Or.inl b
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨_, rfl⟩ := ok
    intro env
    exact (holds_substitute _ _ _ _).2 (proved _ (by simp) _)
  · contradiction

mutual
  theorem check_sound {interpret : Interpretation} {ctx : Context}
      (valid : ctx.Valid interpret) (appeal : Appeal) (accepted : appeal.check ctx = true) :
      appeal.conclusion.Valid interpret := by
    cases appeal with
    | node method result subproofs extras =>
      simp only [Appeal.check, Bool.and_eq_true] at accepted
      exact checkStep_sound valid accepted.1 (checkList_sound valid subproofs accepted.2)

  theorem checkList_sound {interpret : Interpretation} {ctx : Context}
      (valid : ctx.Valid interpret) (appeals : List Appeal) (accepted : Appeal.checkList ctx appeals = true) :
      ∀ f ∈ appeals.map Appeal.conclusion, f.Valid interpret := by
    cases appeals with
    | nil => simp
    | cons appeal appeals =>
      simp only [Appeal.checkList, Bool.and_eq_true] at accepted
      intro f mem
      simp only [List.map_cons, List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact check_sound valid appeal accepted.1
      · exact checkList_sound valid appeals accepted.2 f mem
end

theorem verify_sound {interpret : Interpretation} {ctx next : Context}
    (valid : ctx.Valid interpret) {event : VerifyEvent} (accepted : event.apply ctx = some next) :
    event.statement.Valid interpret ∧ next.Valid interpret := by
  unfold VerifyEvent.apply at accepted
  split at accepted
  next checked =>
    cases accepted
    have statement := checked.1 ▸ check_sound valid event.appeal checked.2
    exact ⟨statement, valid.1, fun f mem => (List.mem_cons.mp mem).elim
      (fun h => h ▸ statement) (valid.2 f)⟩
  next => contradiction

theorem prefixContext_valid (interpret : Interpretation) : prefixContext.Valid interpret := by
  constructor
  · intro f mem env
    simp only [prefixContext, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · rfl
    · simp only [Formula.holds, Term.eval]
      by_cases h₁ : env "X1" = env "Y1"
      · by_cases h₂ : env "X2" = env "Y2"
        · by_cases h₃ : env "X1" = env "X2"
          · exact Or.inr (Or.inr (Or.inr (h₁.symm.trans (h₃.trans h₂))))
          · exact Or.inr (Or.inr (Or.inl h₃))
        · exact Or.inr (Or.inl h₂)
      · exact Or.inl h₁
    · simp [Formula.holds, Term.eval, Object.nil]
  · simp [prefixContext]

end Silmaril.Milawa.Proofs
