module

public import Silmaril.Logic.Milawa.Level8.RewriteIf.Defs
public import Silmaril.Logic.Milawa.Level8.TraceStep.Thms
public import Silmaril.Logic.Milawa.Level8.Inference.Thms
public import Silmaril.Logic.Milawa.Level2.Thms
import Silmaril.Proofs.Logic.Milawa.Level8.Inference
import all Silmaril.Logic.Milawa.Level2.Rules.Defs
import all Silmaril.Logic.Milawa.Level8.Inference.Defs
import all Silmaril.Logic.Milawa.Level8.RewriteIf.Defs

public section

namespace Silmaril.Milawa.Level8.RewriteIf.Proofs

open Inference
open Level1 (Appeal)

local infixr:65 " ⋎ " => Formula.por
local prefix:75 "∼" => Formula.pnot
local notation "Checked" => Level1.level.Accepts

private def twiddleRule : Level2.Rule :=
  (Level2.ruleFor "RW.CREWRITE-TWIDDLE-BLDR").get (by rfl)

private def twiddle2Rule : Level2.Rule :=
  (Level2.ruleFor "RW.CREWRITE-TWIDDLE2-BLDR").get (by rfl)

private theorem twiddle {ctx : Context} {a b c : Formula} {proof : Appeal}
    (premise : Checked ctx proof ((a ⋎ b) ⋎ c)) :
    ∃ p, Level2.reduceStep ctx (.unsupported "RW.CREWRITE-TWIDDLE-BLDR") (b ⋎ a ⋎ c)
      [proof] .none = some p ∧ Checked ctx p (b ⋎ a ⋎ c) := by
  have wf := wellFormed_of_accepts premise
  have output : (b ⋎ a ⋎ c).wellFormed ctx.hasArity = true := by
    simp only [Formula.wellFormed, Bool.and_eq_true] at wf ⊢
    exact ⟨wf.1.2, wf.1.1, wf.2⟩
  obtain ⟨checked, claim⟩ := Level1.accepts_iff.mp premise
  have source : twiddleRule.SourceAccepts ctx "RW.CREWRITE-TWIDDLE-BLDR" (b ⋎ a ⋎ c)
      [((a ⋎ b) ⋎ c)] true := by
    let env : Nat → Formula | 0 => a | 1 => b | _ => c
    exact ⟨rfl, rfl, env, rfl, rfl, by simp [twiddleRule, Level2.ruleFor, Level2.rules]⟩
  apply Level2.reduce_step_accepted
  · simpa only [List.map_cons, List.map_nil, claim] using
      (Level2.step_accepts_iff_source (rule := twiddleRule) (by rfl) ctx _ _ .none).mpr
        ⟨Inference.Proofs.syntaxOf_wellFormed output, source⟩
  · simpa [Appeal.checkForest] using checked

private theorem twiddle2 {ctx : Context} {a b c d : Formula} {proof : Appeal}
    (premise : Checked ctx proof (((a ⋎ b) ⋎ c) ⋎ d)) :
    ∃ p, Level2.reduceStep ctx (.unsupported "RW.CREWRITE-TWIDDLE2-BLDR") ((b ⋎ c) ⋎ a ⋎ d)
      [proof] .none = some p ∧ Checked ctx p ((b ⋎ c) ⋎ a ⋎ d) := by
  have wf := wellFormed_of_accepts premise
  have output : ((b ⋎ c) ⋎ a ⋎ d).wellFormed ctx.hasArity = true := by
    simp only [Formula.wellFormed, Bool.and_eq_true] at wf ⊢
    exact ⟨⟨wf.1.1.2, wf.1.2⟩, wf.1.1.1, wf.2⟩
  obtain ⟨checked, claim⟩ := Level1.accepts_iff.mp premise
  have source : twiddle2Rule.SourceAccepts ctx "RW.CREWRITE-TWIDDLE2-BLDR" ((b ⋎ c) ⋎ a ⋎ d)
      [(((a ⋎ b) ⋎ c) ⋎ d)] true := by
    let env : Nat → Formula | 0 => a | 1 => b | 2 => c | _ => d
    exact ⟨rfl, rfl, env, rfl, rfl, by simp [twiddle2Rule, Level2.ruleFor, Level2.rules]⟩
  apply Level2.reduce_step_accepted
  · simpa only [List.map_cons, List.map_nil, claim] using
      (Level2.step_accepts_iff_source (rule := twiddle2Rule) (by rfl) ctx _ _ .none).mpr
        ⟨Inference.Proofs.syntaxOf_wellFormed output, source⟩
  · simpa [Appeal.checkForest] using checked

private theorem clause_cons (term : Term) (terms : List Term) :
    clause (term :: terms) = some (match clause terms with
      | none => literal term
      | some f => literal term ⋎ f) := by
  cases terms <;> rfl

theorem normalize_accepted {ctx : Context} {box : Hypbox} {term : Term} {f : Formula} {proof : Appeal}
    (premise : Checked ctx proof (under (prepend term box).formula f)) :
    ∃ p, normalize ctx box term f proof = some p ∧
      Checked ctx p (under box.formula (literal term ⋎ f)) := by
  cases hl : clause box.left <;> cases hr : clause box.right
  all_goals simp only [normalize, Hypbox.formula, prepend, clause_cons, under, hl, hr] at premise ⊢
  · exact ⟨_, rfl, premise⟩
  · exact twiddle premise
  · exact twiddle premise
  · exact twiddle2 premise

private theorem branch_accepted {ctx : Context} {step : Step} {term : Term} {f : Formula}
    {proof : Appeal} (empty : step.test.conditional = false → step.target.box = ⟨[], []⟩)
    (wf : termAtbl ctx term = true)
    (premise : Checked ctx proof (under (step.branchBox term).formula f)) :
    ∃ p, step.branchProof ctx term f proof = some p ∧
      Checked ctx p (under step.target.box.formula (literal term ⋎ f)) := by
  cases cond : step.test.conditional
  · have premise : Checked ctx proof f := by
      simpa [Step.branchBox, cond, Hypbox.formula, clause, under] using premise
    have out := expansion (a := literal term) (pequal_formed wf (b := nilTerm) rfl) premise
    exact ⟨expand (literal term) proof, by simp [Step.branchProof, cond], by
      simpa [empty cond, Hypbox.formula, clause, under] using out⟩
  · simpa only [Step.branchProof, Step.branchBox, cond, ite_true] using
      normalize_accepted (show Checked ctx proof (under (prepend term step.target.box).formula f) from
        by simpa [Step.branchBox, cond] using premise)

private def TermsAtbl (args : Terms) (ctx : Context) : Prop :=
  termAtbl ctx args.x1 = true ∧ termAtbl ctx args.x2 = true ∧ termAtbl ctx args.y1 = true ∧
    termAtbl ctx args.y2 = true ∧ termAtbl ctx args.z1 = true ∧ termAtbl ctx args.z2 = true

private theorem if_formed {ctx : Context} {x y z : Term} (arity : TraceArities ctx)
    (wx : termAtbl ctx x = true) (wy : termAtbl ctx y = true) (wz : termAtbl ctx z = true) :
    termAtbl ctx (ifApplication x y z) = true := by
  change (functionName "IF" && ctx.hasArity "IF" 3 &&
    (termAtbl ctx x && (termAtbl ctx y && (termAtbl ctx z && true)))) = true
  simp [functionName, arity.ite, wx, wy, wz]

private theorem negative_formed {ctx : Context} {x : Term} (arity : TraceArities ctx)
    (wx : termAtbl ctx x = true) : termAtbl ctx (negative x) = true := by
  change (functionName "NOT" && ctx.hasArity "NOT" 1 && (termAtbl ctx x && true)) = true
  simp [functionName, arity.not, wx]

private theorem mode_arity {ctx : Context} (arity : TraceArities ctx) (mode : Bool) :
    ctx.hasArity (if mode then "IFF" else "EQUAL") 2 = true := by
  cases mode
  · exact arity.equal
  · exact arity.iff

private theorem rule_formed {ctx : Context} {args : Terms} (arity : TraceArities ctx)
    (wf : TermsAtbl args ctx) (same mode : Bool) :
    (args.rule same mode).wellFormed ctx.hasArity = true := by
  obtain ⟨wx1, wx2, wy1, wy2, wz1, wz2⟩ := wf
  have out := mode_arity arity mode
  have test := relation_formed (iffp := true) arity.iff wx1 wx2
  have yes := relation_formed (iffp := mode) out wy1 wy2
  have no := relation_formed (iffp := mode) out wz1 wz2
  have rhs : termAtbl ctx (args.rhs same) = true := by
    cases same
    · exact if_formed arity wx2 wy2 wz2
    · exact wy2
  have goal := relation_formed (iffp := mode) out (if_formed arity wx1 wy1 wz1) rhs
  have thenLit := pequal_formed (negative_formed arity wx2) (b := nilTerm) rfl
  have elseLit := pequal_formed wx2 (b := nilTerm) rfl
  simp only [Terms.rule, Terms.testFormula, Terms.thenFormula, Terms.elseFormula, Terms.goal,
    Formula.wellFormed, Bool.and_eq_true]
  exact ⟨test, ⟨thenLit, yes⟩, ⟨elseLit, no⟩, goal⟩

private theorem template_formed (ctx : Context) (same : Bool) : TermsAtbl (template same) ctx := by
  cases same <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem bindings_ok {ctx : Context} {args : Terms} (wf : TermsAtbl args ctx) (same : Bool) :
    substitutionOk (args.bindings same) = true := by
  obtain ⟨wx1, wx2, wy1, wy2, wz1, wz2⟩ := wf
  cases same
  · simp [Terms.bindings, substitutionOk, variableName, term_syntax_of_atbl wx1,
      term_syntax_of_atbl wx2, term_syntax_of_atbl wy1, term_syntax_of_atbl wy2,
      term_syntax_of_atbl wz1, term_syntax_of_atbl wz2]
  · simp [Terms.bindings, substitutionOk, variableName, term_syntax_of_atbl wx1,
      term_syntax_of_atbl wx2, term_syntax_of_atbl wy1, term_syntax_of_atbl wy2, term_syntax_of_atbl wz1]

private theorem instantiate_rule (args : Terms) (same mode : Bool)
    (sameRhs : same = true → args.z2 = args.y2) :
    (schema same mode).substitute (args.bindings same) = args.rule same mode := by
  cases same
  · rfl
  · simp only [schema, template, Terms.rule, Terms.testFormula, Terms.thenFormula,
      Terms.elseFormula, Terms.goal, Terms.lhs, Terms.rhs, ite_true, sameRhs rfl]
    rfl

private theorem test_accepted {ctx : Context} {step : Step} {input : Option Appeal}
    (arity : TraceArities ctx) (facts : step.Facts ctx)
    (boxWF : ∀ f ∈ step.target.box.formula.toList, f.wellFormed ctx.hasArity = true)
    (wx1 : termAtbl ctx step.terms.x1 = true)
    (testBox : (step.test.header step.target.box).box = step.target.box)
    (testMode : (step.test.header step.target.box).iffp = true)
    (premise : step.TestProof ctx input) :
    ∃ proof, step.testProof input = some proof ∧
      Checked ctx proof (under step.target.box.formula step.terms.testFormula) := by
  cases h : step.test with
  | reflexive term =>
    have wf : termAtbl ctx term = true := by simpa [Step.terms, h, Test.header] using wx1
    have mem : reflexivityOfIff ∈ ctx.theorems := by simpa [h] using facts.2
    have formed : reflexivityOfIff.wellFormed ctx.hasArity = true :=
      relation_formed arity.iff (a := .var "X") (b := .var "X") rfl rfl
    let proof := theoremInstance reflexivityOfIff [("X", term)]
    have instanceOk : Checked ctx proof (relation true term term) :=
      checked_theoremInstance mem formed [("X", term)]
        (by simp [substitutionOk, variableName, term_syntax_of_atbl wf])
        (show (relation true term term).wellFormed ctx.hasArity = true from relation_formed arity.iff wf wf)
    exact ⟨addHypbox step.target.box.formula proof, by simp [Step.testProof, h, proof], by
      simpa [Step.terms, h, Test.header, Terms.testFormula] using
        add_hypbox step.target.box.formula boxWF instanceOk⟩
  | rewritten kind child =>
    have ⟨p, found, checked⟩ : ∃ p, input = some p ∧ Checked ctx p child.formula := by
      simpa [Step.TestProof, h] using premise
    simp only [h, Test.header] at testBox testMode
    exact ⟨p, by simp [Step.testProof, h, found], by
      simpa [Step.terms, h, Test.header, Terms.testFormula, TraceHeader.formula, testBox, testMode]
        using checked⟩

theorem compile_accepted {ctx : Context} {step : Step} {test : Option Appeal} {yes no : Appeal}
    (guard : step.sourceGuard ctx = true) (arity : TraceArities ctx) (facts : step.Facts ctx)
    (givenTest : step.TestProof ctx test)
    (givenYes : Checked ctx yes step.yes.formula) (givenNo : Checked ctx no step.no.formula) :
    ∃ proof, step.compile ctx test yes no = some proof ∧ Checked ctx proof step.target.formula := by
  simp only [Step.sourceGuard, Bool.and_eq_true, beq_iff_eq, and_assoc] at guard
  obtain ⟨targetWF, testWF, yesWF, noWF, boxGuard, lhsEq, rhsEq, testBox, testMode, yesEq, noEq⟩ := guard
  let args := step.terms
  let mode := step.target.iffp
  let same := step.test.same
  let common := step.target.box.formula
  have boxWF := hypbox_formed ((header_atbl_iff ctx step.target).mp targetWF).1
  have ⟨_, wx1, wx2⟩ := (header_atbl_iff ctx _).mp testWF
  have ⟨_, wy1, wy2⟩ := (header_atbl_iff ctx _).mp yesWF
  have ⟨_, wz1, wz2⟩ := (header_atbl_iff ctx _).mp noWF
  have wf : TermsAtbl args ctx := ⟨wx1, wx2, wy1, wy2, wz1, by
    change termAtbl ctx (if step.test.same then step.yes.rhs else step.no.rhs) = true
    split <;> assumption⟩
  have empty : step.test.conditional = false → step.target.box = ⟨[], []⟩ := by
    intro cond
    simpa [cond] using boxGuard
  have yesInput : Checked ctx yes
      (under (step.branchBox (negative args.x2)).formula (relation mode args.y1 args.y2)) := by
    rw [yesEq] at givenYes
    exact givenYes
  have noInput : Checked ctx no
      (under (step.branchBox args.x2).formula (relation mode args.z1 args.z2)) := by
    rw [noEq] at givenNo
    exact givenNo
  obtain ⟨testProof, testFound, testOK⟩ := test_accepted arity facts boxWF wx1 testBox testMode givenTest
  obtain ⟨yesProof, yesFound, yesOK⟩ := branch_accepted empty (negative_formed arity wx2) yesInput
  obtain ⟨noProof, noFound, noOK⟩ := branch_accepted empty wx2 noInput
  have instantiated := instantiate_rule args same mode (by
    intro h
    simp [args, same, Step.terms, h])
  have rule := checked_theoremInstance facts.1 (rule_formed arity (template_formed ctx same) same mode)
    (args.bindings same) (bindings_ok wf same) (instantiated.symm ▸ rule_formed arity wf same mode)
  rw [instantiated] at rule
  have withBox := add_hypbox common boxWF rule
  let goal := args.goal same mode
  let right := ∼(args.elseFormula mode) ⋎ goal
  let rest := ∼(args.thenFormula mode) ⋎ right
  have afterTest := consume_checked common args.testFormula rest false testOK withBox
  have afterThen := consume_checked common (args.thenFormula mode) right false yesOK afterTest
  have result := consume_checked common (args.elseFormula mode) goal false noOK afterThen
  change step.branchProof ctx (negative step.terms.x2) (relation step.target.iffp step.terms.y1 step.terms.y2) yes =
    some yesProof at yesFound
  change step.branchProof ctx step.terms.x2 (relation step.target.iffp step.terms.z1 step.terms.z2) no =
    some noProof at noFound
  refine ⟨args.combine same mode common testProof yesProof noProof, ?_, ?_⟩
  · simp [Step.compile, testFound, yesFound, noFound]
    rfl
  · change Checked ctx (args.combine same mode common testProof yesProof noProof) (under common goal) at result
    simpa [TraceHeader.formula, lhsEq, rhsEq, args, mode, same, common, goal, Terms.goal] using result

end Silmaril.Milawa.Level8.RewriteIf.Proofs
