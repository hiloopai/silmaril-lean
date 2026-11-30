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

theorem baseFunction_eval_isSome (primitive : BaseFunction) (args : List Object) :
    (primitive.eval args).isSome = true ↔ args.length = primitive.arity := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;>
    cases primitive <;> simp [BaseFunction.eval, BaseFunction.arity]

theorem baseInterpretation_compatible (fallback : Interpretation) :
    (baseInterpretation fallback).BaseCompatible := by
  intro name primitive found
  cases primitive <;> simp [baseInterpretation, found, BaseFunction.eval]

theorem baseValue_isSome (name : String) (args : Arguments) :
    (baseValue name args).isSome = true ↔
      ∃ primitive values, baseFunctions.lookup name = some primitive ∧
        args.quotedValues = some values ∧ values.length = primitive.arity := by
  cases found : baseFunctions.lookup name with
  | none => simp [baseValue, found]
  | some primitive =>
    cases quoted : args.quotedValues <;> simp [baseValue, found, quoted, baseFunction_eval_isSome]

private theorem primitive_eval_agrees {interpret : Interpretation}
    (compatible : interpret.BaseCompatible) {name : String} {primitive : BaseFunction}
    {args : List Object} {value : Object} (found : baseFunctions.lookup name = some primitive)
    (computed : primitive.eval args = some value) : interpret name args = value := by
  have agrees := compatible name primitive found
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;>
    cases primitive <;> simp [BaseFunction.eval] at computed
  all_goals subst value; exact agrees ..

private theorem evalArgs_of_quotedValues (interpret : Interpretation) (env : Valuation)
    (args : Arguments) {values : List Object} (quoted : args.quotedValues = some values) :
    Term.evalArgs interpret env args = values := by
  cases args with
  | nil => simpa [Arguments.quotedValues, Term.evalArgs] using quoted
  | cons head tail =>
    cases head
    case quote value =>
      cases h : tail.quotedValues with
      | none => simp [Arguments.quotedValues, h] at quoted
      | some tailValues =>
        simp only [Arguments.quotedValues, h, Option.map_some, Option.some.injEq] at quoted
        subst values
        simp [Term.evalArgs, Term.eval, evalArgs_of_quotedValues interpret env tail h]
    all_goals simp [Arguments.quotedValues] at quoted
termination_by structural args

theorem baseValue_sound {interpret : Interpretation} (compatible : interpret.BaseCompatible)
    (env : Valuation) {name : String} {args : Arguments} {value : Object}
    (computed : baseValue name args = some value) : (Term.call name args).eval interpret env = value := by
  cases found : baseFunctions.lookup name with
  | none => simp [baseValue, found] at computed
  | some primitive =>
    cases quoted : args.quotedValues with
    | none => simp [baseValue, found, quoted] at computed
    | some values =>
      simp only [Term.eval, evalArgs_of_quotedValues interpret env args quoted]
      exact primitive_eval_agrees compatible found (by simpa [baseValue, found, quoted] using computed)

private theorem evalArgs_map (interpret : Interpretation) (env : Valuation) (args : Arguments) :
    Term.evalArgs interpret env args = args.toList.map (Term.eval interpret env) := by
  cases args with
  | nil => rfl
  | cons head tail => simp [Term.evalArgs, Arguments.toList, evalArgs_map interpret env tail]
termination_by structural args

private theorem functionalEquality_sound (interpret : Interpretation) (env : Valuation)
    (formula : Formula) (left right : List Term)
    (arguments : left.map (Term.eval interpret env) = right.map (Term.eval interpret env))
    (checked : formula.functionalEquality left right = true) : formula.holds interpret env := by
  induction formula generalizing left right with
  | pequal lhs rhs =>
    cases lhs <;> cases rhs <;>
      simp only [Formula.functionalEquality, Bool.false_eq_true, decide_eq_true_eq] at checked
    obtain ⟨rfl, hx, hy⟩ := checked
    simp only [Formula.holds, Term.eval, evalArgs_map, hx, hy, List.map_reverse, arguments]
  | pnot => simp [Formula.functionalEquality] at checked
  | por premise tail ihPremise ih =>
    clear ihPremise
    cases premise with
    | pequal | por => simp [Formula.functionalEquality] at checked
    | pnot arg =>
      cases arg with
      | por | pnot => simp [Formula.functionalEquality] at checked
      | pequal a b =>
        change ¬ a.eval interpret env = b.eval interpret env ∨ tail.holds interpret env
        by_cases h : a.eval interpret env = b.eval interpret env
        · exact Or.inr (ih (a :: left) (b :: right) (by simp [h, arguments]) checked)
        · exact Or.inl h

theorem functionalEquality_valid (interpret : Interpretation) {formula : Formula}
    (checked : formula.functionalEquality [] [] = true) : formula.Valid interpret :=
  fun env => functionalEquality_sound interpret env formula [] [] rfl checked

theorem checkStep_sound {interpret : Interpretation} {ctx : Context}
    (valid : ctx.Valid interpret) (compatible : ctx.baseEval = true → interpret.BaseCompatible)
    {method : Method} {result : Formula}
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
  · exact functionalEquality_valid interpret ok
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    exact fun env => baseValue_sound (compatible ok.1) env ok.2
  · contradiction

mutual
  theorem check_sound {interpret : Interpretation} {ctx : Context}
      (valid : ctx.Valid interpret) (compatible : ctx.baseEval = true → interpret.BaseCompatible)
      (appeal : Appeal) (accepted : appeal.check ctx = true) :
      appeal.conclusion.Valid interpret := by
    cases appeal with
    | node method result subproofs extras =>
      simp only [Appeal.check, Bool.and_eq_true] at accepted
      exact checkStep_sound valid compatible accepted.1 (checkList_sound valid compatible subproofs accepted.2)

  theorem checkList_sound {interpret : Interpretation} {ctx : Context}
      (valid : ctx.Valid interpret) (compatible : ctx.baseEval = true → interpret.BaseCompatible)
      (appeals : List Appeal) (accepted : Appeal.checkList ctx appeals = true) :
      ∀ f ∈ appeals.map Appeal.conclusion, f.Valid interpret := by
    cases appeals with
    | nil => simp
    | cons appeal appeals =>
      simp only [Appeal.checkList, Bool.and_eq_true] at accepted
      intro f mem
      simp only [List.map_cons, List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact check_sound valid compatible appeal accepted.1
      · exact checkList_sound valid compatible appeals accepted.2 f mem
end

theorem verify_sound {interpret : Interpretation} {ctx next : Context}
    (valid : ctx.Valid interpret) (compatible : ctx.baseEval = true → interpret.BaseCompatible)
    {event : VerifyEvent} (accepted : event.apply ctx = some next) :
    event.statement.Valid interpret ∧ next.Valid interpret := by
  unfold VerifyEvent.apply at accepted
  split at accepted
  next checked =>
    cases accepted
    have statement := checked.1 ▸ check_sound valid compatible event.appeal checked.2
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
