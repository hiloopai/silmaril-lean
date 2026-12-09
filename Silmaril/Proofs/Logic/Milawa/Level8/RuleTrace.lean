module

public import Silmaril.Logic.Milawa.Level8.RuleTrace.Defs
public import Silmaril.Logic.Milawa.Level8.RuleTrace.Match.Thms
public import Silmaril.Logic.Milawa.Level8.Inference.Thms
public import Silmaril.Logic.Milawa.Level8.TraceStep.Thms
import all Silmaril.Logic.Milawa.Level8.Inference.Defs

public section

namespace Silmaril.Milawa.Level8.RuleTrace.Proofs

open Inference
open Level1 (Appeal)
local infixr:65 " ⋎ " => Formula.por
local prefix:75 "∼" => Formula.pnot

theorem fieldsOk_iff (app : Application) : app.fieldsOk = true ↔ app.Fields := by
  simp only [Application.fieldsOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, patternMatches_iff, and_assoc]
  exact ⟨fun ⟨shape, sigma, equiv, lhs, rhs⟩ => ⟨shape, sigma, equiv, lhs, rhs⟩,
    fun ⟨shape, sigma, equiv, lhs, rhs⟩ => ⟨shape, sigma, equiv, lhs, rhs⟩⟩

theorem environmentOk_iff (app : Application) (ctx : Context) :
    app.environmentOk ctx = true ↔ app.Environment ctx := by
  simp only [Application.environmentOk, Rule.envOk, sigmaAtbl, List.contains_iff_mem,
    Bool.and_eq_true, List.all_eq_true]
  exact ⟨fun ⟨⟨arity, member⟩, bindings⟩ => ⟨arity, member, bindings⟩,
    fun ⟨arity, member, bindings⟩ => ⟨⟨arity, member⟩, bindings⟩⟩

private theorem rule_formula_eq (rule : Rule) :
    rule.formula = ruleClause (rule.hyps.map Hypothesis.term) (literal (binary rule.equiv rule.lhs rule.rhs)) := by
  simp only [Rule.formula, ruleClause, List.foldr_map]
  rfl

private theorem clause_substitute (sigma : Substitution) (hyps : List Term) (result : Formula) :
    (ruleClause hyps result).substitute sigma =
      ruleClause (hyps.map (Term.substitute sigma)) (result.substitute sigma) := by
  induction hyps with
  | nil => rfl
  | cons hyp rest ih =>
    change literal (notTerm (hyp.substitute sigma)) ⋎ (ruleClause rest result).substitute sigma =
      literal (notTerm (hyp.substitute sigma)) ⋎ ruleClause (rest.map (Term.substitute sigma)) (result.substitute sigma)
    rw [ih]

theorem instantiatedClause_eq {app : Application} (fields : app.Fields) :
    app.rule.formula.substitute app.sigma = app.instantiatedClause := by
  have lhs := fields.lhs.substitute_eq
  rw [rule_formula_eq, clause_substitute]
  change ruleClause ((app.rule.hyps.map Hypothesis.term).map (Term.substitute app.sigma))
    (literal (binary app.rule.equiv (app.rule.lhs.substitute app.sigma)
      (app.rule.rhs.substitute app.sigma))) = app.instantiatedClause
  simp only [lhs, fields.rhs, Application.instantiatedClause, Application.hypotheses,
    Application.nonNilClaim, List.map_map, Function.comp_def]

theorem binary_atbl {ctx : Context} {name : String} {a b : Term} (valid : functionName name = true)
    (arity : ctx.hasArity name 2 = true) (wa : termAtbl ctx a = true) (wb : termAtbl ctx b = true) :
    termAtbl ctx (binary name a b) = true := by
  simp only [termAtbl, binary, Term.wellFormed, Arguments.wellFormed, Arguments.length, Bool.and_eq_true]
  exact ⟨⟨valid, arity⟩, wa, wb, trivial⟩

theorem not_atbl {ctx : Context} {arg : Term} (arity : ctx.hasArity "NOT" 1 = true)
    (wf : termAtbl ctx arg = true) : termAtbl ctx (notTerm arg) = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, arity⟩,
    Bool.and_eq_true_iff.mpr ⟨wf, rfl⟩⟩

private theorem clause_formed {ctx : Context} {hyps : List Term} {claim : Formula}
    (arity : hyps ≠ [] → ctx.hasArity "NOT" 1 = true)
    (formed : ∀ term ∈ hyps, termAtbl ctx term = true)
    (wf : claim.wellFormed ctx.hasArity = true) :
    (ruleClause hyps claim).wellFormed ctx.hasArity = true := by
  induction hyps with
  | nil => exact wf
  | cons term rest ih =>
    have unary := arity (by simp)
    have first := pequal_formed (not_atbl unary (formed term (by simp))) (by rfl : termAtbl ctx nilTerm = true)
    exact Bool.and_eq_true_iff.mpr ⟨first,
      ih (fun _ => unary) (fun t member => formed t (List.mem_cons_of_mem _ member))⟩

theorem application_instance {ctx : Context} {app : Application}
    (fields : app.Fields) (env : app.Environment ctx) (target : app.target.atbl ctx = true)
    (notArity : app.rule.hyps ≠ [] → ctx.hasArity "NOT" 1 = true)
    (hyps : ∀ term ∈ app.hypotheses, termAtbl ctx term = true) :
    Level1.level.Accepts ctx (theoremInstance app.rule.formula app.sigma) app.instantiatedClause := by
  have shape := fields.shape
  simp only [Rule.shapeOk, Bool.and_eq_true, and_assoc] at shape
  have equivName := shape.1
  have ruleWF := env.ruleArity
  simp only [Rule.arityOk, Bool.and_eq_true, and_assoc] at ruleWF
  obtain ⟨arity, wl, wr, original, _⟩ := ruleWF
  have ruleFormulaWF : app.rule.formula.wellFormed ctx.hasArity = true := by
    rw [rule_formula_eq]
    refine clause_formed (fun ne => notArity (fun empty => ne (by simp [empty]))) ?_ ?_
    · intro term member
      obtain ⟨hyp, within, rfl⟩ := List.mem_map.mp member
      exact List.all_eq_true.mp original hyp within
    · exact pequal_formed (binary_atbl equivName arity wl wr) (by rfl : termAtbl ctx nilTerm = true)
  obtain ⟨_, lhs, rhs⟩ := (header_atbl_iff ctx app.target).mp target
  have instanceWF : app.instantiatedClause.wellFormed ctx.hasArity = true :=
    clause_formed (fun ne => notArity (fun empty => ne (by simp [Application.hypotheses, empty]))) hyps
      (pequal_formed (binary_atbl equivName arity lhs rhs) (by rfl : termAtbl ctx nilTerm = true))
  have eq := instantiatedClause_eq fields
  rw [← eq] at instanceWF ⊢
  exact checked_theoremInstance env.member ruleFormulaWF app.sigma fields.sigma instanceWF

private theorem comparison_atbl {ctx : Context} {mode : Bool} {a b : Term}
    (arity : ctx.hasArity (if mode then "IFF" else "EQUAL") 2 = true)
    (wa : termAtbl ctx a = true) (wb : termAtbl ctx b = true) :
    termAtbl ctx (relationTerm mode a b) = true := by
  cases mode <;> exact binary_atbl rfl arity wa wb

private theorem substitution_xy {ctx : Context} {a b : Term}
    (wa : termAtbl ctx a = true) (wb : termAtbl ctx b = true) :
    substitutionOk [("X", a), ("Y", b)] = true := by
  simp [substitutionOk, variableName, term_syntax_of_atbl wa, term_syntax_of_atbl wb]

private theorem nonNilToTruth_accepted {ctx : Context} {common : Option Formula} {mode : Bool}
    {a b : Term} {proof : Appeal}
    (box : ∀ f ∈ common.toList, f.wellFormed ctx.hasArity = true)
    (arity : ctx.hasArity (if mode then "IFF" else "EQUAL") 2 = true)
    (wa : termAtbl ctx a = true) (wb : termAtbl ctx b = true)
    (fact : truthCases mode ∈ ctx.theorems)
    (given : Level1.level.Accepts ctx proof (under common (literal (relationTerm mode a b)))) :
    Level1.level.Accepts ctx (nonNilToTruth common mode a b proof) (under common (relation mode a b)) := by
  let isNil := Formula.pequal (relationTerm mode a b) nilTerm
  have schemaTerm := comparison_atbl (a := .var "X") (b := .var "Y") arity rfl rfl
  have wf := comparison_atbl arity wa wb
  have rule : Level1.level.Accepts ctx (theoremInstance (truthCases mode) [("X", a), ("Y", b)])
      (isNil ⋎ relation mode a b) :=
    checked_theoremInstance fact (Bool.and_eq_true_iff.mpr ⟨pequal_formed schemaTerm rfl, pequal_formed schemaTerm rfl⟩)
      _ (substitution_xy wa wb) (Bool.and_eq_true_iff.mpr ⟨pequal_formed wf rfl, pequal_formed wf rfl⟩)
  exact consume_checked common isNil (relation mode a b) true given (add_hypbox common box rule)

private theorem liftEqualToIff_accepted {ctx : Context} {common : Option Formula} {a b : Term} {proof : Appeal}
    (box : ∀ f ∈ common.toList, f.wellFormed ctx.hasArity = true)
    (eqArity : ctx.hasArity "EQUAL" 2 = true) (iffArity : ctx.hasArity "IFF" 2 = true)
    (wa : termAtbl ctx a = true) (wb : termAtbl ctx b = true) (fact : iffFromEqual ∈ ctx.theorems)
    (given : Level1.level.Accepts ctx proof (under common (relation false a b))) :
    Level1.level.Accepts ctx (liftEqualToIff common a b proof) (under common (relation true a b)) := by
  have rule : Level1.level.Accepts ctx (theoremInstance iffFromEqual [("X", a), ("Y", b)])
      (∼(relation false a b) ⋎ relation true a b) :=
    checked_theoremInstance fact
      (Bool.and_eq_true_iff.mpr ⟨relation_formed eqArity rfl rfl, relation_formed iffArity rfl rfl⟩)
      _ (substitution_xy wa wb)
      (Bool.and_eq_true_iff.mpr ⟨relation_formed eqArity wa wb, relation_formed iffArity wa wb⟩)
  exact consume_checked common (relation false a b) (relation true a b) false given (add_hypbox common box rule)

theorem finish_accepted {ctx : Context} {app : Application} {proof : Appeal}
    (fields : app.Fields) (env : app.Environment ctx) (target : app.target.atbl ctx = true)
    (facts : app.OutputFacts ctx)
    (given : Level1.level.Accepts ctx proof (under app.target.box.formula app.nonNilClaim)) :
    Level1.level.Accepts ctx (app.finish proof) app.target.formula := by
  obtain ⟨box, lhs, rhs⟩ := (header_atbl_iff ctx app.target).mp target
  have formed := hypbox_formed box
  have arity := env.ruleArity
  simp only [Rule.arityOk, Bool.and_eq_true, and_assoc] at arity
  rcases fields.equiv with equal | ⟨iff, mode⟩
  · have mode : app.ruleMode = false := by simp [Application.ruleMode, equal]
    have eqArity : ctx.hasArity "EQUAL" 2 = true := equal ▸ arity.1
    have nonNil : Level1.level.Accepts ctx proof
        (under app.target.box.formula (literal (relationTerm false app.target.lhs app.target.rhs))) := by
      simpa [Application.nonNilClaim, relationTerm, equal] using given
    have fact : truthCases false ∈ ctx.theorems := mode ▸ facts.1
    have result := nonNilToTruth_accepted (mode := false) formed eqArity lhs rhs fact nonNil
    cases resultMode : app.target.iffp with
    | false => simpa [Application.finish, Application.needsIff, mode, TraceHeader.formula, resultMode] using result
    | true =>
      have lift : app.needsIff = true := by simp [Application.needsIff, mode, resultMode]
      have ⟨iffArity, theoremFact⟩ := facts.2 lift
      simpa [Application.finish, lift, mode, TraceHeader.formula, resultMode] using
        liftEqualToIff_accepted formed eqArity iffArity lhs rhs theoremFact result
  · have ruleMode : app.ruleMode = true := by simp [Application.ruleMode, iff]
    have iffArity : ctx.hasArity "IFF" 2 = true := iff ▸ arity.1
    have nonNil : Level1.level.Accepts ctx proof
        (under app.target.box.formula (literal (relationTerm true app.target.lhs app.target.rhs))) := by
      simpa [Application.nonNilClaim, relationTerm, iff] using given
    have fact : truthCases true ∈ ctx.theorems := ruleMode ▸ facts.1
    have result := nonNilToTruth_accepted (mode := true) formed iffArity lhs rhs fact nonNil
    simpa [Application.finish, Application.needsIff, ruleMode, TraceHeader.formula, mode] using result

theorem unconditional_accepted {ctx : Context} {app : Application}
    (guard : app.unconditionalGuard ctx = true) (facts : app.OutputFacts ctx) :
    Level1.level.Accepts ctx app.compileUnconditional app.target.formula := by
  simp only [Application.unconditionalGuard, Application.sourceGuard, Bool.and_eq_true, List.isEmpty_iff,
    fieldsOk_iff, environmentOk_iff] at guard
  obtain ⟨⟨⟨fields, env⟩, target⟩, empty⟩ := guard
  have rule := application_instance fields env target (fun ne => (ne empty).elim)
    (fun term member => by simp [Application.hypotheses, empty] at member)
  have instantiated : app.instantiatedClause = app.nonNilClaim := by
    simp [Application.instantiatedClause, Application.hypotheses, ruleClause, empty]
  rw [instantiated] at rule
  exact finish_accepted fields env target facts
    (add_hypbox _ (hypbox_formed ((header_atbl_iff ctx app.target).mp target).1) rule)

end Silmaril.Milawa.Level8.RuleTrace.Proofs
