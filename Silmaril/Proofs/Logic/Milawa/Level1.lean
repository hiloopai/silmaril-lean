module

public import Silmaril.Logic.Milawa.Level1.Defs

public section

namespace Silmaril.Milawa.Proofs

universe u v

open Level1

private def substitutedEnv (interpret : Interpretation) (env : Valuation)
    (sigma : Substitution) : Valuation :=
  fun name => ((sigma.lookup name).getD (.var name)).eval interpret env

mutual
  private theorem eval_substitute (interpret : Interpretation) (env : Valuation)
      (sigma : Substitution) (term : Term) :
      (term.substitute sigma).eval interpret env =
        term.eval interpret (substitutedEnv interpret env sigma) := by
    cases term with
    | var => rfl
    | quote => rfl
    | call _ args => simp only [Term.substitute, Term.eval, evalArgs_substitute interpret env sigma args]
    | lambda _ _ args =>
      simp only [Term.substitute, Term.eval, evalArgs_substitute interpret env sigma args]

  private theorem evalArgs_substitute (interpret : Interpretation) (env : Valuation)
      (sigma : Substitution) (args : Arguments) :
      (args.substitute sigma).eval interpret env =
        args.eval interpret (substitutedEnv interpret env sigma) := by
    cases args with
    | nil => rfl
    | cons head tail =>
      simp only [Arguments.substitute, Arguments.eval, eval_substitute interpret env sigma head,
        evalArgs_substitute interpret env sigma tail]
end

private theorem holds_substitute (interpret : Interpretation) (env : Valuation)
    (sigma : Substitution) (f : Formula) :
    (f.substitute sigma).holds interpret env ↔ f.holds interpret (substitutedEnv interpret env sigma) := by
  induction f <;> simp_all only [Formula.substitute, Formula.holds, eval_substitute]

mutual
  private theorem eval_congr_scope (interpret : Interpretation) {env env' : Valuation}
      {arity : String → Nat → Bool} {scope : String → Bool} (term : Term)
      (wf : term.wellFormed arity scope = true) (agree : ∀ x, scope x = true → env x = env' x) :
      term.eval interpret env = term.eval interpret env' := by
    cases term with
    | var name =>
      simp only [Term.wellFormed, Bool.and_eq_true] at wf
      exact agree name wf.2
    | quote => rfl
    | call name args =>
      simp only [Term.wellFormed, Bool.and_eq_true] at wf
      simp only [Term.eval, evalArgs_congr_scope interpret args wf.2 agree]
    | lambda formals body args =>
      simp only [Term.wellFormed, Bool.and_eq_true] at wf
      simp only [Term.eval, evalArgs_congr_scope interpret args wf.2 agree]

  private theorem evalArgs_congr_scope (interpret : Interpretation) {env env' : Valuation}
      {arity : String → Nat → Bool} {scope : String → Bool} (args : Arguments)
      (wf : args.wellFormed arity scope = true) (agree : ∀ x, scope x = true → env x = env' x) :
      args.eval interpret env = args.eval interpret env' := by
    cases args with
    | nil => rfl
    | cons head tail =>
      simp only [Arguments.wellFormed, Bool.and_eq_true] at wf
      simp only [Arguments.eval, eval_congr_scope interpret head wf.1 agree,
        evalArgs_congr_scope interpret tail wf.2 agree]
end

private theorem eval_zip_lookup (interpret : Interpretation) (env : Valuation)
    (names : List String) (args : Arguments) (x : String) :
    ((names.zip args.toList).lookup x).map (Term.eval interpret env) =
      (names.zip (args.eval interpret env)).lookup x := by
  induction names generalizing args with
  | nil => rfl
  | cons name names ih =>
    cases args with
    | nil => rfl
    | cons head tail =>
      simp only [Arguments.toList, Arguments.eval, List.zip_cons_cons, List.lookup_cons]
      split <;> simp [ih]

private theorem lookup_zip_ne_none (names : List String) (values : List Object) (x : String)
    (len : names.length = values.length) (mem : x ∈ names) :
    (names.zip values).lookup x ≠ none := by
  induction names generalizing values with
  | nil => simp at mem
  | cons name names ih =>
    cases values with
    | nil => simp at len
    | cons value values =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      simp only [List.mem_cons] at mem
      simp only [List.zip_cons_cons, List.lookup_cons]
      split
      · simp
      · exact ih values len (mem.resolve_left (by simpa using ‹(x == name) = false›))

private theorem evalArgs_length (interpret : Interpretation) (env : Valuation) (args : Arguments) :
    (args.eval interpret env).length = args.length := by
  induction args using Arguments.rec (motive_1 := fun _ => True) <;>
    simp [Arguments.eval, Arguments.length, *]

private theorem beta_sound (interpret : Interpretation) (env : Valuation) (formals : List String)
    (body : Term) (actuals : Arguments) (arity : String → Nat → Bool)
    (wf : (Term.lambda formals body actuals).wellFormed arity (fun _ => true) = true) :
    (Term.lambda formals body actuals).eval interpret env =
      (body.substitute (formals.zip actuals.toList)).eval interpret env := by
  simp only [Term.wellFormed, Bool.and_eq_true, beq_iff_eq] at wf
  rw [eval_substitute]
  simp only [Term.eval]
  apply eval_congr_scope interpret body wf.1.2
  intro name inScope
  have len := wf.1.1.2
  have present := lookup_zip_ne_none formals (actuals.eval interpret env) name
    (by rw [evalArgs_length]; exact len) (by simpa using inScope)
  have same := eval_zip_lookup interpret env formals actuals name
  unfold substitutedEnv
  cases h : (formals.zip actuals.toList).lookup name with
  | none => simp [h] at same; exact (present same.symm).elim
  | some term => simp [h] at same; simp [← same]

private theorem evalArgs_eq_map (interpret : Interpretation) (env : Valuation) (args : Arguments) :
    args.eval interpret env = args.toList.map (Term.eval interpret env) := by
  induction args using Arguments.rec (motive_1 := fun _ => True) <;>
    simp [Arguments.eval, Arguments.toList, *]

private theorem evalArgs_eq_quoted (interpret : Interpretation) (env : Valuation)
    (args : Arguments) {values : List Object} (h : args.quoted = some values) :
    args.eval interpret env = values := by
  cases args with
  | nil => simpa [Arguments.quoted, Arguments.eval] using h
  | cons head tail =>
    cases head <;> simp only [Arguments.quoted] at h <;> try contradiction
    case quote value =>
      cases ht : tail.quoted with
      | none => simp [ht] at h
      | some rest =>
        simp [ht] at h
        subst values
        simp [Arguments.eval, Term.eval, evalArgs_eq_quoted interpret env tail ht]

private theorem functionalEquality_sound (interpret : Interpretation) (env : Valuation)
    (f : Formula) (left right : List Term) (ok : functionalEqualityOk left right f = true)
    (equal : left.map (Term.eval interpret env) = right.map (Term.eval interpret env)) :
    f.holds interpret env := by
  unfold functionalEqualityOk at ok
  split at ok
  · obtain ⟨rfl, hl, hr⟩ := of_decide_eq_true ok
    simp [Formula.holds, Term.eval, evalArgs_eq_map, hl, hr, List.map_reverse, equal]
  · rename_i lhs rhs rest
    change (lhs.eval interpret env ≠ rhs.eval interpret env) ∨ rest.holds interpret env
    by_cases eq : lhs.eval interpret env = rhs.eval interpret env
    · exact Or.inr (functionalEquality_sound interpret env rest _ _ ok (by simp [eq, equal]))
    · exact Or.inl eq
  · contradiction

private theorem holds_disjoin (interpret : Interpretation) (env : Valuation)
    (head : Formula) (tail : List Formula) :
    (disjoin head tail).holds interpret env ↔
      head.holds interpret env ∨ ∃ f ∈ tail, f.holds interpret env := by
  induction tail generalizing head with
  | nil => simp [disjoin]
  | cons next tail ih => simp [disjoin, Formula.holds, ih]

private theorem induction_sound {interpret : Interpretation} (compatible : Compatible interpret)
    {f : Formula} {premises : List Formula} {measure : Term} {cases : InductionCases}
    (ok : inductionOk f premises measure cases = true)
    (proved : ∀ p ∈ premises, p.Valid interpret) : f.Valid interpret := by
  simp only [inductionOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨_, basis, step, ordinal, decrease⟩ := ok
  let rank := measure.eval interpret
  let wf : WellFounded (fun env' env => OrdinalLt interpret (rank env') (rank env)) :=
    InvImage.wf rank compatible.ordinal
  intro env
  induction env using wf.induction with
  | h env ih =>
    rcases (holds_disjoin _ _ _ _).mp (proved _ basis env) with holds | ⟨q, mem, hq⟩
    · exact holds
    obtain ⟨⟨_, sigmas⟩, row, rfl⟩ := List.mem_map.mp mem
    rcases (holds_disjoin _ _ _ _).mp (proved _ (step (_, sigmas) row) env) with
      holds | ⟨p, hp, holds⟩
    · exact holds
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (holds hq).elim
    obtain ⟨sigma, hsigma, rfl⟩ := List.mem_map.mp hp
    let env' := substitutedEnv interpret env sigma
    have desc := (proved _ (decrease (_, sigmas) row sigma hsigma) env).resolve_left
      (fun hnq => hnq hq)
    change interpret "ORD<" [(measure.substitute sigma).eval interpret env, rank env] = .truth at desc
    rw [eval_substitute] at desc
    have pred : OrdinalLt interpret (rank env') (rank env) :=
      ⟨proved _ ordinal env', proved _ ordinal env, desc⟩
    exact (holds ((holds_substitute interpret env sigma f).mpr (ih env' pred))).elim

private theorem step_sound {interpret : Interpretation} {ctx : Context}
    (compatible : Compatible interpret) (valid : ctx.Satisfies interpret)
    {method : Method} {result : Formula} {premises : List Formula} {extras : Extras}
    (accepted : step ctx method result premises extras = true)
    (proved : ∀ f ∈ premises, f.Valid interpret) : result.Valid interpret := by
  simp only [step, Bool.and_eq_true] at accepted
  obtain ⟨_, ok⟩ := accepted
  split at ok <;> try simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  · exact valid.axioms _ ok.2
  · exact valid.theorems _ ok.2
  · obtain ⟨_, rfl⟩ := ok
    exact fun _ => (Classical.em _).symm
  · exact fun env => functionalEquality_sound interpret env _ [] [] ok.1 rfl
  · obtain ⟨wf, rfl⟩ := ok
    simp only [Formula.wellFormed, Bool.and_eq_true] at wf
    exact fun env => beta_sound interpret env _ _ _ _ wf.1
  · obtain ⟨_, rfl⟩ := ok
    exact fun env => Or.inr (proved _ List.mem_cons_self env)
  · obtain ⟨rfl, rfl⟩ := ok
    exact fun env => Or.elim (proved _ List.mem_cons_self env) id id
  · obtain ⟨rfl, rfl, rfl⟩ := ok
    intro env
    rcases proved _ List.mem_cons_self env with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · obtain ⟨rfl, rfl, rfl⟩ := ok
    intro env
    have lhs := proved _ List.mem_cons_self env
    have rhs := proved _ (List.mem_cons_of_mem _ List.mem_cons_self) env
    rcases lhs with ha | hb
    · exact Or.inr (rhs.resolve_left (fun hn => hn ha))
    · exact Or.inl hb
  · obtain ⟨_, rfl⟩ := ok
    exact fun env => (holds_substitute _ _ _ _).mpr (proved _ List.mem_cons_self _)
  · obtain ⟨_, rfl⟩ := ok
    exact fun env => (holds_substitute _ _ _ _).mpr (proved _ List.mem_cons_self _)
  · exact induction_sound compatible ok proved
  · rename_i name args result _
    have eq : args.quoted >>= baseEval name = some result := ok.2
    cases h : args.quoted with
    | none => simp [h] at eq
    | some values =>
      intro env
      simp only [Formula.holds, Term.eval, evalArgs_eq_quoted interpret env args h]
      exact compatible.base name values result (by simpa [h] using eq)
  · contradiction

private theorem step_wellFormed {ctx : Context}
    {method : Method} {result : Formula} {premises : List Formula} {extras : Extras}
    (accepted : step ctx method result premises extras = true)
    (proved : ∀ f ∈ premises, f.wellFormed ctx.hasArity = true) :
    result.wellFormed ctx.hasArity = true := by
  simp only [step, Bool.and_eq_true] at accepted
  obtain ⟨_, ok⟩ := accepted
  split at ok <;> try simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  · exact ok.1
  · exact ok.1
  · obtain ⟨wf, rfl⟩ := ok
    simp [Formula.wellFormed, wf]
  · exact ok.2
  · exact ok.1
  · obtain ⟨wf, rfl⟩ := ok
    simp [Formula.wellFormed, wf, proved _ List.mem_cons_self]
  · obtain ⟨rfl, rfl⟩ := ok
    have wf := proved _ List.mem_cons_self
    simpa [Formula.wellFormed] using wf
  · obtain ⟨rfl, rfl, rfl⟩ := ok
    have wf := proved _ List.mem_cons_self
    simp only [Formula.wellFormed, Bool.and_eq_true] at wf ⊢
    exact ⟨⟨wf.1, wf.2.1⟩, wf.2.2⟩
  · obtain ⟨rfl, rfl, rfl⟩ := ok
    have left := proved _ List.mem_cons_self
    have right := proved _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [Formula.wellFormed, Bool.and_eq_true] at left right ⊢
    exact ⟨left.2, right.2⟩
  · exact ok.1
  · exact ok.1.1
  · rename_i measure cases
    simp only [inductionOk, Bool.and_eq_true, decide_eq_true_eq] at ok
    have wf := proved _ ok.2.1
    cases cases with
    | nil => exact wf
    | cons row rows =>
      simp only [basisStep, List.map_cons, disjoin, Formula.wellFormed, Bool.and_eq_true] at wf
      exact wf.1
  · simp only [Formula.wellFormed]
    change (_ && true) = true
    simpa only [Bool.and_true] using ok.1
  · contradiction

theorem derives_wellFormed {ctx : Context} {f : Formula} (derivation : Derives ctx f) :
    f.wellFormed ctx.hasArity = true := by
  induction derivation with
  | step ok _ ih => exact step_wellFormed ok ih

theorem derives_sound {ctx : Context} {interpret : Interpretation} {f : Formula}
    (compatible : Compatible interpret) (satisfies : ctx.Satisfies interpret)
    (derivation : Derives ctx f) : f.Valid interpret := by
  induction derivation with
  | step ok _ ih => exact step_sound compatible satisfies ok ih

mutual
  private theorem tree_derives {ctx : Context} (appeal : Appeal)
      (accepted : appeal.checkTree ctx = true) : Derives ctx appeal.claim := by
    cases appeal with
    | node method claim children extras =>
      simp only [Appeal.checkTree, Bool.and_eq_true] at accepted
      exact .step accepted.1 (forest_derives children accepted.2)

  private theorem forest_derives {ctx : Context} (appeals : List Appeal)
      (accepted : Appeal.checkForest ctx appeals = true) :
      ∀ f ∈ appeals.map Appeal.claim, Derives ctx f := by
    cases appeals with
    | nil => simp
    | cons appeal appeals =>
      simp only [Appeal.checkForest, Bool.and_eq_true] at accepted
      intro f mem
      simp only [List.map_cons, List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact tree_derives appeal accepted.1
      · exact forest_derives appeals accepted.2 f mem
end

theorem level_contract : Level1.level.Contract := by
  intro ctx appeal f accepted
  change (if appeal.checkTree ctx then some appeal.claim else none) = some f at accepted
  split at accepted
  · cases accepted
    exact tree_derives appeal ‹appeal.checkTree ctx = true›
  · contradiction

private theorem forest_witness {ctx : Context} (premises : List Formula)
    (witness : ∀ f ∈ premises, ∃ appeal, Level1.level.Accepts ctx appeal f) :
    ∃ appeals, Appeal.checkForest ctx appeals = true ∧ appeals.map Appeal.claim = premises := by
  induction premises with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons f fs ih =>
    obtain ⟨a, ha⟩ := witness f List.mem_cons_self
    change (if a.checkTree ctx then some a.claim else none) = some f at ha
    split at ha
    · obtain ⟨as, checked, claims⟩ := ih (fun g hg => witness g (List.mem_cons_of_mem f hg))
      cases ha
      exact ⟨a :: as, by simp [Appeal.checkForest, checked, ‹a.checkTree ctx = true›], by simp [claims]⟩
    · contradiction

theorem derives_witness {ctx : Context} {f : Formula} (derivation : Derives ctx f) :
    ∃ appeal, Level1.level.Accepts ctx appeal f := by
  induction derivation with
  | @step method f premises extras ok _ ih =>
    obtain ⟨children, checked, claims⟩ := forest_witness premises ih
    refine ⟨.node method f children extras, ?_⟩
    simp [Level.Accepts, Level1.level, Appeal.checkTree, Appeal.claim, claims, checked, ok]

theorem refines_contract {Input : Type u} {Lower : Type v} {upper : Level Input} {lower : Level Lower}
    (refinement : upper.Refines lower) (contract : lower.Contract) : upper.Contract := by
  intro ctx input conclusion accepted
  obtain ⟨_, _, lowerAccepted⟩ := refinement.preserves accepted
  exact contract lowerAccepted

end Silmaril.Milawa.Proofs
