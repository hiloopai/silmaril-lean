module

public import Silmaril.Logic.Milawa.Defs

public section

namespace Silmaril.Milawa.Proofs

theorem lambdaBinderValid_iff (formals : List String) (body : Term) (actuals : Arguments) :
    lambdaBinderValid formals body actuals = true ↔
      (∀ name ∈ formals, variableName name = true) ∧ formals.Nodup ∧
        (∀ name ∈ body.freeVars, name ∈ formals) ∧ formals.length = actuals.length := by
  simp [lambdaBinderValid, and_assoc]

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
    | lambdaApp formals body actuals =>
      simp only [Term.substitute, Term.eval, evalArgs_substitute interpret env sigma actuals]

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

mutual
  theorem eval_agree (interpret : Interpretation) (env other : Valuation) (term : Term)
      (agree : ∀ name ∈ term.freeVars, env name = other name) :
      term.eval interpret env = term.eval interpret other := by
    cases term with
    | var name => exact agree name (by simp [Term.freeVars])
    | quote => rfl
    | call name args =>
      simp only [Term.eval, evalArgs_agree interpret env other args agree]
    | lambdaApp formals body actuals =>
      simp only [Term.eval, evalArgs_agree interpret env other actuals agree]

  private theorem evalArgs_agree (interpret : Interpretation) (env other : Valuation) (args : Arguments)
      (agree : ∀ name ∈ args.freeVars, env name = other name) :
      Term.evalArgs interpret env args = Term.evalArgs interpret other args := by
    cases args with
    | nil => rfl
    | cons head tail =>
      simp only [Arguments.freeVars, List.mem_append] at agree
      simp only [Term.evalArgs,
        eval_agree interpret env other head (fun name mem => agree name (Or.inl mem)),
        evalArgs_agree interpret env other tail (fun name mem => agree name (Or.inr mem))]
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

theorem evalArgs_map (interpret : Interpretation) (env : Valuation) (args : Arguments) :
    Term.evalArgs interpret env args = args.toList.map (Term.eval interpret env) := by
  cases args with
  | nil => rfl
  | cons head tail => simp [Term.evalArgs, Arguments.toList, evalArgs_map interpret env tail]
termination_by structural args

theorem length_toList (args : Arguments) : args.toList.length = args.length := by
  cases args with
  | nil => rfl
  | cons head tail => simp [Arguments.toList, Arguments.length, length_toList tail]
termination_by structural args

private theorem lookup_zip_map {α β : Type} (f : α → β) (formals : List String)
    (args : List α) (name : String) :
    (formals.zip (args.map f)).lookup name = ((formals.zip args).lookup name).map f := by
  induction formals generalizing args with
  | nil => rfl
  | cons formal formals ih =>
    cases args with
    | nil => rfl
    | cons arg args =>
      cases hit : name == formal <;> simp [List.lookup_cons, hit, ih]

theorem lookup_zip_isSome {α : Type} {formals : List String} {args : List α}
    {name : String} (length : formals.length ≤ args.length) (mem : name ∈ formals) :
    ((formals.zip args).lookup name).isSome := by
  rw [← List.map_fst_zip length] at mem
  obtain ⟨entry, inPairs, rfl⟩ := List.mem_map.mp mem
  exact List.lookup_isSome_iff.mpr ⟨entry, inPairs, by simp⟩

theorem eval_substitute_zip (interpret : Interpretation) (env : Valuation)
    (formals : List String) (actuals : List Term) (body : Term)
    (closed : ∀ name ∈ body.freeVars, name ∈ formals) (length : formals.length = actuals.length) :
    (body.substitute (formals.zip actuals)).eval interpret env =
      body.eval interpret (bindValues formals (actuals.map (Term.eval interpret env))) := by
  rw [eval_substitute]
  apply eval_agree
  intro name inBody
  have bound := lookup_zip_isSome (args := actuals) (Nat.le_of_eq length) (closed name inBody)
  rw [bindValues, lookup_zip_map]
  cases entry : (formals.zip actuals).lookup name with
  | none => simp [entry] at bound
  | some term => rfl

theorem eval_beta (interpret : Interpretation) (env : Valuation)
    {formals : List String} {body : Term} {actuals : Arguments}
    (binder : lambdaBinderValid formals body actuals = true) :
    (Term.lambdaApp formals body actuals).eval interpret env =
      (body.substitute (formals.zip actuals.toList)).eval interpret env := by
  obtain ⟨_, _, closed, length⟩ := (lambdaBinderValid_iff formals body actuals).mp binder
  rw [Term.eval, evalArgs_map]
  exact (eval_substitute_zip interpret env formals actuals.toList body closed
    (length.trans (length_toList actuals).symm)).symm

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

theorem holds_disjoin (interpret : Interpretation) (env : Valuation)
    (head : Formula) (tail : List Formula) :
    (head.disjoin tail).holds interpret env ↔
      head.holds interpret env ∨ ∃ f ∈ tail, f.holds interpret env := by
  induction tail generalizing head with
  | nil => simp [Formula.disjoin]
  | cons next rest ih => simp [Formula.disjoin, Formula.holds, ih]

theorem induction_sound {interpret : Interpretation} (wf : WellFounded interpret.ordinalLt)
    {data : InductionData} {result : Formula}
    (proved : ∀ f ∈ data.obligations result, f.Valid interpret) : result.Valid interpret := by
  have basis := proved (data.basis result) (by simp [InductionData.obligations])
  have ordinal := proved data.ordinal (by simp [InductionData.obligations])
  let measureValue (env : Valuation) : interpret.OrdinalValues :=
    ⟨data.measure.eval interpret env, ordinal env⟩
  intro env
  refine (InvImage.wf measureValue wf).induction (C := fun env => result.holds interpret env) env ?_
  intro env smaller
  rcases (holds_disjoin _ _ _ _).mp (basis env) with goal | ⟨q, inCases, active⟩
  · exact goal
  obtain ⟨branch, inBranches, rfl⟩ := List.mem_map.mp inCases
  have step := proved (branch.step result) (by
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨branch, inBranches, List.mem_cons_self⟩) env
  rcases (holds_disjoin _ _ _ _).mp step with goal | ⟨negative, inStep, refuted⟩
  · exact goal
  rw [List.mem_cons] at inStep
  rcases inStep with rfl | inSubstitutions
  · exact False.elim (refuted active)
  obtain ⟨sigma, inSigmas, rfl⟩ := List.mem_map.mp inSubstitutions
  have decrease := proved (branch.decrease data.measure sigma) (by
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨branch, inBranches,
      List.mem_cons_of_mem _ (List.mem_map_of_mem inSigmas)⟩) env
  let stepEnv (name : String) := ((sigma.lookup name).getD (.var name)).eval interpret env
  have decreases : InvImage interpret.ordinalLt measureValue stepEnv env := by
    change interpret "ORD<" [data.measure.eval interpret stepEnv, data.measure.eval interpret env] = .symbol "T"
    rw [← eval_substitute interpret env sigma data.measure]
    exact decrease.resolve_left (fun inactive => inactive active)
  exact False.elim (refuted ((holds_substitute _ _ _ _).mpr (smaller stepEnv decreases)))

theorem checkStep_sound {interpret : Interpretation} {ctx : Context}
    (valid : ctx.Valid interpret) (compatible : ctx.baseEval = true → interpret.BaseCompatible)
    (ordinal : ctx.induction = true → WellFounded interpret.ordinalLt)
    {method : Method} {result : Formula}
    {premises : List Formula} {extras : Option Substitution}
    (accepted : checkStep ctx method result premises extras = true)
    (proved : ∀ f ∈ premises, f.Valid interpret) : result.Valid interpret := by
  simp only [checkStep, checkStepWithArity, Bool.and_eq_true] at accepted
  obtain ⟨formed, ok⟩ := accepted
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
  · simp only [decide_eq_true_eq] at ok
    simp only [Formula.wellFormed, Term.wellFormed, Bool.and_eq_true] at formed
    intro env
    rw [← ok]
    exact eval_beta interpret env formed.1.1.1
  · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc] at ok
    exact induction_sound (ordinal ok.1) (fun obligation mem => proved _ (ok.2.2 obligation mem))
  · contradiction

mutual
  theorem check_sound {interpret : Interpretation} {ctx : Context}
      (valid : ctx.Valid interpret) (compatible : ctx.baseEval = true → interpret.BaseCompatible)
      (ordinal : ctx.induction = true → WellFounded interpret.ordinalLt)
      (appeal : Appeal) (accepted : appeal.check ctx = true) :
      appeal.conclusion.Valid interpret := by
    cases appeal with
    | node method result subproofs extras =>
      simp only [Appeal.check, Appeal.checkWithArity, Bool.and_eq_true] at accepted
      exact checkStep_sound valid compatible ordinal accepted.1
        (checkList_sound valid compatible ordinal subproofs accepted.2)

  theorem checkList_sound {interpret : Interpretation} {ctx : Context}
      (valid : ctx.Valid interpret) (compatible : ctx.baseEval = true → interpret.BaseCompatible)
      (ordinal : ctx.induction = true → WellFounded interpret.ordinalLt)
      (appeals : List Appeal) (accepted : Appeal.checkList ctx appeals = true) :
      ∀ f ∈ appeals.map Appeal.conclusion, f.Valid interpret := by
    cases appeals with
    | nil => simp
    | cons appeal appeals =>
      simp only [Appeal.checkList, Appeal.checkListWithArity, Bool.and_eq_true] at accepted
      intro f mem
      simp only [List.map_cons, List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact check_sound valid compatible ordinal appeal accepted.1
      · exact checkList_sound valid compatible ordinal appeals accepted.2 f mem
end

theorem verify_sound {interpret : Interpretation} {ctx next : Context}
    (valid : ctx.Valid interpret) (compatible : ctx.baseEval = true → interpret.BaseCompatible)
    (ordinal : ctx.induction = true → WellFounded interpret.ordinalLt)
    {event : VerifyEvent} (accepted : event.apply ctx = some next) :
    event.statement.Valid interpret ∧ next.Valid interpret := by
  unfold VerifyEvent.apply VerifyEvent.applyWith at accepted
  split at accepted
  next checked =>
    cases accepted
    have statement := checked.1 ▸ check_sound valid compatible ordinal event.appeal checked.2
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
