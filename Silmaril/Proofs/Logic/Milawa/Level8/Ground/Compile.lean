module

public import Silmaril.Proofs.Logic.Milawa.Level8.Ground.Equality
public import Silmaril.Logic.Milawa.Level8.TraceStep.Thms
import all Silmaril.Logic.Milawa.Level8.Inference.Defs

public section

namespace Silmaril.Milawa.Level8.Ground.Proofs

open Inference
open Level1 (Appeal)

private theorem quotedArgs_quoted (values : List Object) : (quotedArgs values).quoted = some values := by
  induction values with
  | nil => rfl
  | cons value rest ih =>
    change (value :: ·) <$> (quotedArgs rest).quoted = some (value :: rest)
    simp [ih]

private theorem drop_fresh_binding (formals : List String) (sigma : Substitution)
    (name : String) (value : Term) (fresh : name ∉ formals) :
    (Arguments.ofList (formals.map Term.var)).substitute ((name, value) :: sigma) =
      (Arguments.ofList (formals.map Term.var)).substitute sigma := by
  induction formals with
  | nil => rfl
  | cons arg rest ih =>
    have ne : (arg == name) = false := beq_eq_false_iff_ne.mpr (fun h => fresh (by simp [h]))
    have tailFresh : name ∉ rest := fun h => fresh (List.mem_cons_of_mem _ h)
    simp [Arguments.ofList, Arguments.substitute, Term.substitute, List.lookup, ne, ih tailFresh]

private theorem substitute_formals (formals : List String) (values : List Object)
    (unique : formals.Nodup) (count : formals.length = values.length) :
    (Arguments.ofList (formals.map Term.var)).substitute (bindValues formals values) =
      quotedArgs values := by
  induction formals generalizing values with
  | nil =>
    cases values with
    | nil => rfl
    | cons _ _ => simp at count
  | cons name rest ih =>
    cases values with
    | nil => simp at count
    | cons value values =>
      have ⟨fresh, tailUnique⟩ := List.nodup_cons.mp unique
      have tailCount : rest.length = values.length := by simpa using count
      change Arguments.cons ((Term.var name).substitute ((name, .quote value) :: bindValues rest values))
        ((Arguments.ofList (rest.map Term.var)).substitute ((name, .quote value) :: bindValues rest values)) =
        .cons (.quote value) (quotedArgs values)
      rw [drop_fresh_binding rest _ name (.quote value) fresh, ih values tailUnique tailCount]
      simp [Term.substitute, List.lookup]

private theorem bindValues_ok (formals : List String) (values : List Object)
    (names : formals.all variableName = true) : substitutionOk (bindValues formals values) = true := by
  apply List.all_eq_true.mpr
  intro entry mem
  obtain ⟨key, term⟩ := entry
  have ⟨formalMem, valueMem⟩ := List.of_mem_zip mem
  obtain ⟨value, _, rfl⟩ := List.mem_map.mp valueMem
  simp [List.all_eq_true.mp names key formalMem, Term.syntaxOk, Term.wellFormed]

private def definitionInstance {ctx : Context} (d : Definition) (values : List Object)
    (live : definitionGuard ctx d = true) (count : d.formals.length = values.length)
    (lhs : Formed ctx (.call d.name (quotedArgs values)))
    (rhs : Formed ctx (d.body.substitute (bindValues d.formals values))) :
    Equation ctx (.call d.name (quotedArgs values))
      (d.body.substitute (bindValues d.formals values)) := by
  simp only [definitionGuard, Bool.and_eq_true, decide_eq_true_eq] at live
  rcases live with ⟨⟨⟨⟨names, unique⟩, _⟩, wellFormed⟩, member⟩
  let sigma := bindValues d.formals values
  have matching : d.equation.substitute sigma =
      .pequal (.call d.name (quotedArgs values)) (d.body.substitute sigma) := by
    simp [Definition.equation, Formula.substitute, Term.substitute, sigma,
      substitute_formals d.formals values unique count]
  have formed := pequal_formed lhs rhs
  refine ⟨axiomInstance d.equation sigma, ?_⟩
  rw [← matching]
  exact checked_axiomInstance member wellFormed sigma
    (bindValues_ok d.formals values names) (matching ▸ formed)

private def notNil {ctx : Context} (facts : ProofFacts ctx) {term : Term} {value : Object}
    (nonNil : value ≠ .nil) (eq : Equation ctx term (.quote value)) : Checked ctx (literal term) := by
  let sigma : Substitution := [("X", .quote value), ("Y", nilTerm), ("Z", term)]
  have lhs : term.wellFormed ctx.hasArity (fun _ => true) = true := eq.formed.1
  have syntaxOk : term.wellFormed (fun _ _ => true) (fun _ => true) = true := term_syntax_of_atbl eq.formed.1
  have namesOk : substitutionOk sigma = true := by
    simp [sigma, substitutionOk, variableName, nilTerm, Term.syntaxOk, Term.wellFormed, syntaxOk]
  have rule : Checked ctx (.por (.pequal (.quote value) nilTerm)
      (.por (.pnot (.pequal term (.quote value))) (literal term))) :=
    ⟨theoremInstance substituteIntoNotPequal sigma, by
      exact checked_theoremInstance facts.substituteIntoNotPequal (by rfl) sigma namesOk
        (by simp [substituteIntoNotPequal, sigma, Formula.substitute, Term.substitute, List.lookup,
          Formula.wellFormed, lhs, nilTerm, Term.wellFormed])⟩
  let quoteProof : Checked ctx (literal (.quote value)) :=
    ⟨quoteNonNil value, quote_non_nil facts.equalArity nonNil facts.equalWhenSame facts.notTOrNotNil⟩
  exact resolve false eq (resolve true quoteProof rule)

private def ifSelection {ctx : Context} (facts : ProofFacts ctx) {test yes no : Term}
    (formed : Formed ctx (ifTerm test yes no)) (nonNil : Bool)
    (condition : Checked ctx (if nonNil then literal test else .pequal test nilTerm)) :
    Equation ctx (ifTerm test yes no) (if nonNil then yes else no) := by
  have parts :
      (functionName "IF" && ctx.hasArity "IF" 3 &&
        (termAtbl ctx test && (termAtbl ctx yes && (termAtbl ctx no && true)))) = true := formed
  have ⟨testOk, yesOk, noOk⟩ : Formed ctx test ∧ Formed ctx yes ∧ Formed ctx no := by
    simpa only [Bool.and_true, Bool.and_eq_true] using (Bool.and_eq_true_iff.mp parts).2
  let sigma : Substitution := [("X", test), ("Y", yes), ("Z", no)]
  have namesOk : substitutionOk sigma = true := by
    simp [sigma, substitutionOk, variableName, term_syntax_of_atbl testOk,
      term_syntax_of_atbl yesOk, term_syntax_of_atbl noOk]
  have conditionWF := pequal_formed testOk (b := nilTerm) rfl
  cases nonNil
  · have instanceWF : (ifWhenNil.substitute sigma).wellFormed ctx.hasArity = true :=
      Bool.and_eq_true_iff.mpr ⟨conditionWF, pequal_formed formed noOk⟩
    have rule : Checked ctx (.por (literal test) (.pequal (ifTerm test yes no) no)) :=
      ⟨axiomInstance ifWhenNil sigma, checked_axiomInstance facts.ifWhenNil
        (by simp [ifWhenNil, literal, Formula.wellFormed, ifTerm, Term.wellFormed,
          Arguments.wellFormed, Arguments.length, functionName, variableName, facts.ifArity, nilTerm])
        sigma namesOk instanceWF⟩
    exact resolve false condition rule
  · have instanceWF : (ifWhenNonNil.substitute sigma).wellFormed ctx.hasArity = true :=
      Bool.and_eq_true_iff.mpr ⟨conditionWF, pequal_formed formed yesOk⟩
    have rule : Checked ctx (.por (.pequal test nilTerm) (.pequal (ifTerm test yes no) yes)) :=
      ⟨axiomInstance ifWhenNonNil sigma, checked_axiomInstance facts.ifWhenNonNil
        (by simp [ifWhenNonNil, Formula.wellFormed, ifTerm, Term.wellFormed,
          Arguments.wellFormed, Arguments.length, functionName, variableName, facts.ifArity, nilTerm])
        sigma namesOk instanceWF⟩
    exact resolve true condition rule

mutual
  /-- Compile the recorded evaluator operations to a checked PEQUAL appeal.
  The result value and input term are shared indices. -/
  def compile {ctx : Context} (facts : ProofFacts ctx) {term : Term} {value : Object}
      (evaluated : Evaluation ctx term value) : Equation ctx term (.quote value) :=
    match evaluated with
    | .quote value => reflexive facts (a := .quote value) rfl
    | .ifNil formed condition selected =>
      let testProof := compile facts condition
      let armProof := compile facts selected
      transitive facts (ifSelection facts formed false testProof) armProof
    | .ifNonNil formed nonNil condition selected =>
      let testProof := compile facts condition
      let armProof := compile facts selected
      transitive facts (ifSelection facts formed true (notNil facts nonNil testProof)) armProof
    | .primitive (name := name) (values := values) (value := value) formed arguments computed =>
      let congruence := (compileArgs facts arguments).named formed
      let evaluated : Equation ctx (.call name (quotedArgs values)) (.quote value) :=
        ⟨node .baseEval _, base_eval congruence.formed.2 (by simp [quotedArgs_quoted, computed])⟩
      transitive facts congruence evaluated
    | .defined d formed live arguments count body =>
      let congruence := (compileArgs facts arguments).named formed
      let evaluated := compile facts body
      let instanceProof := definitionInstance d _ live count congruence.formed.2 evaluated.formed.1
      transitive facts congruence (transitive facts instanceProof evaluated)
    | .lambda formals body (values := values) formed arguments computed =>
      let congruence := (compileArgs facts arguments).lambda facts formed
      let evaluated := compile facts computed
      have sub : formals.zip (quotedArgs values).toList = bindValues formals values := by
        simp [quotedArgs, bindValues]
      have bodyOk : Formed ctx (body.substitute (formals.zip (quotedArgs values).toList)) :=
        sub.symm ▸ evaluated.formed.1
      let unfolded := transitive facts congruence (beta congruence.formed.2 bodyOk)
      transitive facts unfolded (sub.symm ▸ evaluated)
  termination_by structural evaluated

  def compileArgs {ctx : Context} (facts : ProofFacts ctx) {args : Arguments} {values : List Object}
      (evaluated : EvaluatedArguments ctx args values) : PairedArgs ctx args (quotedArgs values) :=
    match evaluated with
    | .nil => .nil
    | .cons first rest => .cons (compile facts first) (compileArgs facts rest)
  termination_by structural evaluated
end

private def directlyRelate {ctx : Context} (facts : ProofFacts ctx) {term : Term} {value : Object}
    (mode : Bool) (eq : Equation ctx term (.quote value)) :
    Checked ctx (relation mode term (.quote value)) :=
  ⟨relationFromPequal none mode term (.quote value) eq.val,
    relation_from_pequal (by simp) (by cases mode <;> first | exact facts.equalArity | exact facts.iffArity)
      eq.formed.1 eq.formed.2 (by cases mode <;> first | exact facts.equalWhenSame | exact facts.iffFromPequal)
      eq.property⟩

private def canonicalIff {ctx : Context} (facts : ProofFacts ctx) {term : Term} {value : Object}
    (nonNil : value ≠ .nil) (eq : Equation ctx term (.quote value)) :
    Checked ctx (relation true term truthTerm) := by
  let sigma : Substitution := [("X", term)]
  have lhs := eq.formed.1
  have namesOk : substitutionOk sigma = true := by
    simp [sigma, substitutionOk, variableName, term_syntax_of_atbl lhs]
  have instanceWF : Formula.wellFormed ctx.hasArity
      (.por (.pequal term nilTerm) (relation true term truthTerm)) = true :=
    Bool.and_eq_true_iff.mpr ⟨pequal_formed lhs (b := nilTerm) rfl,
      relation_formed facts.iffArity lhs (b := truthTerm) rfl⟩
  have rule : Checked ctx (.por (.pequal term nilTerm) (relation true term truthTerm)) :=
    ⟨theoremInstance iffTWhenNonNil sigma, by
      exact checked_theoremInstance facts.iffTWhenNonNil
        (by simp [iffTWhenNonNil, relation, binary, Formula.wellFormed, Term.wellFormed,
          Arguments.wellFormed, Arguments.length, variableName, functionName, facts.iffArity, nilTerm, truthTerm])
        sigma namesOk instanceWF⟩
  exact resolve true (notNil facts nonNil eq) rule

private def compileRelation {ctx : Context} (facts : ProofFacts ctx) (mode : Bool)
    {term : Term} {value : Object} (eq : Equation ctx term (.quote value)) :
    Checked ctx (relation mode term (resultTerm mode value)) := by
  cases mode
  · exact directlyRelate facts false eq
  · by_cases hNil : value = .nil
    · simpa [resultTerm, hNil] using directlyRelate facts true eq
    · by_cases hTruth : value = .truth
      · simpa [resultTerm, hTruth, Object.truth, Object.nil] using directlyRelate facts true eq
      · simpa [resultTerm, hNil, truthTerm] using canonicalIff facts hNil eq

def compileStep {ctx : Context} (facts : ProofFacts ctx) {step : Step} (result : step.Result ctx) :
    Checked ctx step.header.formula := by
  let main := compileRelation facts step.header.iffp (compile facts result.evaluated)
  have boxOk := ((header_atbl_iff ctx step.header).mp result.formed).1
  simp only [TraceHeader.formula, result.resultEq]
  exact ⟨addHypbox step.header.box.formula main.val,
    add_hypbox _ (hypbox_formed boxOk) main.property⟩

theorem facts_of_guard {ctx : Context} (guard : proofFactsGuard ctx = true) : ProofFacts ctx := by
  simp only [proofFactsGuard, Bool.and_eq_true, decide_eq_true_eq] at guard
  rcases guard with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨equalArity, iffArity⟩, ifArity⟩, refl⟩, symm⟩,
    trans⟩, equalSame⟩, iffPequal⟩, notT⟩, substitute⟩, ifNil⟩, ifNonNil⟩, iffT⟩
  exact ⟨equalArity, iffArity, ifArity, refl, symm, trans, equalSame, iffPequal, notT, substitute,
    ifNil, ifNonNil, iffT⟩

def reduce (ctx : Context) (step : Step) : Option Appeal :=
  if guard : proofFactsGuard ctx = true then
    (step.evaluate ctx).map fun result => (compileStep (facts_of_guard guard) result).val
  else none

theorem sourceGuard_fields (step : Step) (ctx : Context) :
    step.sourceGuard ctx = (step.header.atbl ctx &&
      recognizes ctx step.depth step.header.lhs step.header.rhs step.header.iffp) := by
  cases formed : step.header.atbl ctx
  · simp [Step.sourceGuard, Step.evaluate, formed]
  cases result : recognize ctx step.depth step.header.lhs step.header.rhs step.header.iffp <;>
    simp [Step.sourceGuard, Step.evaluate, recognizes, formed, result]

theorem sourceGuard_iff (step : Step) (ctx : Context) :
    step.sourceGuard ctx = true ↔
      step.header.atbl ctx = true ∧
        ∃ value, eval ctx step.depth step.header.lhs = some value ∧
          step.header.rhs = resultTerm step.header.iffp value := by
  cases formed : step.header.atbl ctx
  · simp [Step.sourceGuard, Step.evaluate, formed]
  cases h : Ground.evaluate ctx step.depth step.header.lhs with
  | none => simp [Step.sourceGuard, Step.evaluate, formed, recognize, eval, h]
  | some computed =>
    rcases computed with ⟨value, evaluated⟩
    by_cases resultEq : step.header.rhs = resultTerm step.header.iffp value <;>
      simp [Step.sourceGuard, Step.evaluate, formed, recognize, eval, h, resultEq]

theorem reduce_accepted {ctx : Context} {step : Step} {goal : Formula}
    (accepted : level.Accepts ctx step goal) :
    ∃ appeal, reduce ctx step = some appeal ∧ Level1.level.Accepts ctx appeal goal := by
  unfold Level.Accepts level at accepted
  cases facts : proofFactsGuard ctx
  · simp [facts] at accepted
  cases evaluated : step.evaluate ctx with
  | none => simp [facts, Step.sourceGuard, evaluated] at accepted
  | some result =>
    simp [facts, Step.sourceGuard, evaluated] at accepted
    subst goal
    let checked := compileStep (facts_of_guard facts) result
    exact ⟨checked.val, by simp [reduce, facts, evaluated, checked], checked.property⟩

end Silmaril.Milawa.Level8.Ground.Proofs
