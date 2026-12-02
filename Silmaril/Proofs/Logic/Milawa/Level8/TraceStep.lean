module

public import Silmaril.Logic.Milawa.Level8.TraceStep.Defs
public import Silmaril.Logic.Milawa.Level8.Inference.Thms
import all Silmaril.Logic.Milawa.Level8.TraceStep.Defs
import all Silmaril.Logic.Milawa.Level8.Inference.Defs

public section

namespace Silmaril.Milawa.Level8.Proofs

open Inference
open Level1 (Appeal)

local infixr:65 " ⋎ " => Formula.por
local prefix:75 "∼" => Formula.pnot

private theorem literal_formed {ctx : Context} {term : Term} (wf : termAtbl ctx term = true) :
    (literal term).wellFormed ctx.hasArity = true := by
  simp [literal, nilTerm, Formula.wellFormed, Term.wellFormed,
    show term.wellFormed ctx.hasArity (fun _ => true) = true from wf]

private theorem disjoin_formed {ctx : Context} {head : Formula} {tail : List Formula}
    (hd : head.wellFormed ctx.hasArity = true)
    (tl : ∀ f ∈ tail, f.wellFormed ctx.hasArity = true) :
    (Level1.disjoin head tail).wellFormed ctx.hasArity = true := by
  induction tail generalizing head with
  | nil => exact hd
  | cons f fs ih =>
    exact Bool.and_eq_true_iff.mpr ⟨hd, ih (tl f (by simp)) (fun g mem => tl g (by simp [mem]))⟩

private theorem clause_formed {ctx : Context} {terms : List Term} {f : Formula}
    (wf : terms.all (termAtbl ctx) = true) (formula : clause terms = some f) :
    f.wellFormed ctx.hasArity = true := by
  cases terms with
  | nil => simp [clause] at formula
  | cons head tail =>
    obtain ⟨here, rest⟩ := Bool.and_eq_true_iff.mp wf
    have fEq := Option.some.inj formula
    rw [← fEq]
    refine disjoin_formed (literal_formed here) ?_
    intro lit mem
    obtain ⟨term, within, rfl⟩ := List.mem_map.mp mem
    exact literal_formed (List.all_eq_true.mp rest term within)

theorem hypbox_formed {ctx : Context} {box : Hypbox}
    (wf : box.atbl ctx = true) : ∀ f ∈ box.formula.toList, f.wellFormed ctx.hasArity = true := by
  have ⟨left, right⟩ := Bool.and_eq_true_iff.mp wf
  intro f mem
  cases hl : clause box.left <;> cases hr : clause box.right
  all_goals simp [Hypbox.formula, hl, hr] at mem
  · subst f
    exact clause_formed right hr
  · subst f
    exact clause_formed left hl
  · subst f
    exact Bool.and_eq_true_iff.mpr ⟨clause_formed left hl, clause_formed right hr⟩

theorem relation_formed {ctx : Context} {iffp : Bool} {a b : Term}
    (arity : ctx.hasArity (if iffp then "IFF" else "EQUAL") 2 = true)
    (left : termAtbl ctx a = true) (right : termAtbl ctx b = true) :
    (relation iffp a b).wellFormed ctx.hasArity = true := by
  have aw : a.wellFormed ctx.hasArity (fun _ => true) = true := left
  have bw : b.wellFormed ctx.hasArity (fun _ => true) = true := right
  cases iffp <;> simp [relation, binary, truthTerm, Formula.wellFormed, Term.wellFormed,
    Arguments.wellFormed, Arguments.length, functionName, aw, bw] at * <;> assumption

theorem weakening_witness {ctx : Context} {step : WeakeningStep} {child : Appeal}
    (guard : step.sourceGuard ctx = true)
    (premise : Level1.level.Accepts ctx child step.child.formula) :
    Level1.level.Accepts ctx (step.witness child) step.target.formula := by
  simp only [WeakeningStep.sourceGuard, weakeningMatches, Bool.and_eq_true, beq_iff_eq, and_assoc] at guard
  obtain ⟨formed, _, left, right, mode, lhs, rhs⟩ := guard
  have box : step.child.box.formula = none := by simp [Hypbox.formula, left, right, clause]
  have childFormula : step.child.formula = relation step.target.iffp step.target.lhs step.target.rhs := by
    simp [TraceHeader.formula, box, under, mode, lhs, rhs]
  rw [childFormula] at premise
  exact add_hypbox _ (hypbox_formed (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp formed).1).1)
    premise

theorem transitivity_witness {ctx : Context} {step : TransitivityStep} {first second : Appeal}
    (guard : step.sourceGuard ctx = true)
    (arity : ctx.hasArity (if step.target.iffp then "IFF" else "EQUAL") 2 = true)
    (schema : relationTransitivity step.target.iffp ∈ ctx.theorems)
    (firstAccepted : Level1.level.Accepts ctx first step.first.formula)
    (secondAccepted : Level1.level.Accepts ctx second step.second.formula) :
    Level1.level.Accepts ctx (step.witness first second) step.target.formula := by
  simp only [TransitivityStep.sourceGuard, transitivityMatches, Bool.and_eq_true, beq_iff_eq, and_assoc] at guard
  obtain ⟨target, firstFormed, _, mode1, mode2, box1, box2, lhs, middle, rhs⟩ := guard
  have ⟨boxAndLhs, rhsWF⟩ := Bool.and_eq_true_iff.mp target
  have ⟨boxWF, lhsWF⟩ := Bool.and_eq_true_iff.mp boxAndLhs
  have midWF := (Bool.and_eq_true_iff.mp firstFormed).2
  let common := step.target.box.formula
  let mode := step.target.iffp
  let a := step.target.lhs
  let b := step.first.rhs
  let c := step.target.rhs
  let ab := relation mode a b
  let bc := relation mode b c
  let ac := relation mode a c
  let sigma : Substitution := [("X", a), ("Y", b), ("Z", c)]
  have lhsProof : Level1.level.Accepts ctx first (under common ab) := by
    simpa [TraceHeader.formula, common, ab, mode, a, b, mode1, box1, lhs] using firstAccepted
  have rhsProof : Level1.level.Accepts ctx second (under common bc) := by
    simpa [TraceHeader.formula, common, bc, mode, b, c, mode2, box2, ← middle, rhs] using secondAccepted
  have schemaFormed : (relationTransitivity mode).wellFormed ctx.hasArity = true := by
    change ctx.hasArity (if mode then "IFF" else "EQUAL") 2 = true at arity
    have vx : termAtbl ctx (.var "X") = true := rfl
    have vy : termAtbl ctx (.var "Y") = true := rfl
    have vz : termAtbl ctx (.var "Z") = true := rfl
    simp [relationTransitivity, Formula.wellFormed, relation_formed arity vx vy,
      relation_formed arity vy vz, relation_formed arity vx vz]
  have substOK : substitutionOk sigma = true := by
    simp [sigma, substitutionOk, variableName, term_syntax_of_atbl lhsWF,
      term_syntax_of_atbl midWF, term_syntax_of_atbl rhsWF, a, b, c]
  have specialized : (relationTransitivity mode).substitute sigma = (∼ab ⋎ ∼bc ⋎ ac) := by
    cases h : step.target.iffp <;> rfl
  have formed : ((relationTransitivity mode).substitute sigma).wellFormed ctx.hasArity = true := by
    rw [specialized]
    exact Bool.and_eq_true_iff.mpr ⟨relation_formed arity lhsWF midWF,
      Bool.and_eq_true_iff.mpr ⟨relation_formed arity midWF rhsWF, relation_formed arity lhsWF rhsWF⟩⟩
  have thm := checked_theoremInstance schema schemaFormed sigma substOK formed
  rw [specialized] at thm
  have under := add_hypbox common (hypbox_formed boxWF) thm
  have partialProof := consume_checked common ab (∼bc ⋎ ac) false lhsProof under
  exact consume_checked common bc ac false rhsProof partialProof

private theorem close_hypbox {ctx : Context} {goal rel : Formula} {refutation relationProof : Appeal}
    (contradiction : Level1.level.Accepts ctx refutation (∼rel))
    (premise : Level1.level.Accepts ctx relationProof (goal ⋎ rel)) :
    Level1.level.Accepts ctx
      (consume none rel goal true refutation (commute goal rel relationProof)) goal :=
  consume_checked none rel goal true contradiction (commutativity premise)

theorem constant_contradiction_witness {ctx : Context} {step : ConstantContradiction}
    {relationProof : Appeal} (guard : step.sourceGuard ctx = true)
    (arity : ctx.hasArity (if step.header.iffp then "IFF" else "EQUAL") 2 = true)
    (fact : step.requiredTheorem ∈ ctx.theorems)
    (premise : Level1.level.Accepts ctx relationProof step.header.formula) :
    ∃ goal witness, step.header.box.formula = some goal ∧
      step.witness relationProof = some witness ∧ Level1.level.Accepts ctx witness goal := by
  have ⟨_, endpointGuard⟩ := Bool.and_eq_true_iff.mp guard
  have ⟨_, present⟩ := Bool.and_eq_true_iff.mp (show
    (step.header.box.atbl ctx && step.header.box.formula.isSome) = true from
      (Bool.and_eq_true_iff.mp guard).1)
  cases hBox : step.header.box.formula with
  | none => simp [hBox] at present
  | some goal =>
    have related : Level1.level.Accepts ctx relationProof
        (goal ⋎ relation step.header.iffp step.header.lhs step.header.rhs) := by
      simpa [TraceHeader.formula, hBox, under] using premise
    cases step with
    | iffNilTruth box =>
      have formed : iffNilTruthContradiction.wellFormed ctx.hasArity = true :=
        relation_formed (iffp := true) arity rfl rfl
      have neg := checked_theorem fact formed
      refine ⟨goal, _, rfl, ?_, close_hypbox neg related⟩
      simp [ConstantContradiction.witness, hBox]
      rfl
    | equalUnequalQuotes box lhs rhs =>
      have different : lhs ≠ rhs := by simpa using endpointGuard
      let comparison := binary "EQUAL" (.quote lhs) (.quote rhs)
      have wf : termAtbl ctx comparison = true := by
        change ctx.hasArity "EQUAL" 2 = true at arity
        simpa [comparison, binary, termAtbl, Term.wellFormed, functionName,
          Arguments.wellFormed, Arguments.length] using arity
      have evaluated : ((Arguments.cons (.quote lhs) (.cons (.quote rhs) .nil)).quoted
          >>= Level1.baseEval "EQUAL") = some Object.nil := by
        simp [Arguments.quoted, Level1.baseEval, Object.bool, different]
      have eq := base_eval wf evaluated
      have neg := not_t_from_nil wf fact eq
      refine ⟨goal, _, rfl, ?_, close_hypbox neg related⟩
      simp [ConstantContradiction.witness, hBox, comparison]
      rfl

theorem betaMatches_iff (lhs rhs : Term) :
    betaMatches lhs rhs = true ↔ ∃ formals body actuals,
      lhs = .lambda formals body actuals ∧ body.substitute (formals.zip actuals.toList) = rhs := by
  cases lhs <;> simp [betaMatches]
  case lambda formals body actuals =>
    constructor
    · intro matchRhs
      exact ⟨formals, body, actuals, ⟨rfl, rfl, rfl⟩, matchRhs⟩
    · rintro ⟨_, _, _, ⟨rfl, rfl, rfl⟩, matchRhs⟩
      exact matchRhs

theorem header_atbl_iff (ctx : Context) (h : TraceHeader) :
    h.atbl ctx = true ↔ h.box.atbl ctx = true ∧ termAtbl ctx h.lhs = true ∧
      termAtbl ctx h.rhs = true := by
  simp [TraceHeader.atbl, Bool.and_eq_true, and_assoc]

theorem mode_arity {ctx : Context} (arities : TraceArities ctx) (mode : Bool) :
    ctx.hasArity (if mode then "IFF" else "EQUAL") 2 = true := by
  cases mode
  · exact arities.equal
  · exact arities.iff

private theorem if_term_atbl {ctx : Context} {a b c : Term} :
    termAtbl ctx (ifTerm a b c) = true ↔
      ctx.hasArity "IF" 3 = true ∧ termAtbl ctx a = true ∧ termAtbl ctx b = true ∧
        termAtbl ctx c = true := by
  simp [ifTerm, termAtbl, Term.wellFormed, Arguments.wellFormed, Arguments.length, functionName]

private theorem not_term_atbl {ctx : Context} {a : Term}
    (arity : ctx.hasArity "NOT" 1 = true) (wf : termAtbl ctx a = true) :
    termAtbl ctx (notTerm a) = true := by
  simpa [notTerm, termAtbl, Term.wellFormed, Arguments.wellFormed, Arguments.length, functionName,
    arity] using wf

private theorem reflexive_instance {ctx : Context} {a : Term}
    (wf : termAtbl ctx a = true) (fact : pequalReflexivity ∈ ctx.axioms) :
    Level1.level.Accepts ctx (axiomInstance pequalReflexivity [("X", a)]) (.pequal a a) :=
  checked_axiomInstance fact rfl [("X", a)]
    (by simp [substitutionOk, variableName, term_syntax_of_atbl wf]) (pequal_formed wf wf)

theorem fail_witness {ctx : Context} {h : TraceHeader}
    (arity : TraceArities ctx) (wf : h.atbl ctx = true)
    (matching : LeafMethod.fail.guard h = true) (fact : relationReflexivity h.iffp ∈ ctx.theorems) :
    Level1.level.Accepts ctx (failWitness h) h.formula := by
  have same : h.lhs = h.rhs := by simpa [LeafMethod.guard] using matching
  obtain ⟨boxWF, lhsWF, _⟩ := (header_atbl_iff ctx h).mp wf
  have selected := mode_arity arity h.iffp
  have result : Level1.level.Accepts ctx
      (theoremInstance (relationReflexivity h.iffp) [("X", h.lhs)])
      (relation h.iffp h.lhs h.lhs) :=
    checked_theoremInstance fact (relation_formed selected rfl rfl) _
      (by simp [substitutionOk, variableName, term_syntax_of_atbl lhsWF])
      (relation_formed selected lhsWF lhsWF)
  simpa [failWitness, TraceHeader.formula, ← same] using add_hypbox _ (hypbox_formed boxWF) result

theorem beta_witness {ctx : Context} {h : TraceHeader}
    (arity : TraceArities ctx) (wf : h.atbl ctx = true)
    (matching : LeafMethod.beta.guard h = true) (facts : conversionFact ctx h.iffp) :
    Level1.level.Accepts ctx (betaWitness h) h.formula := by
  obtain ⟨boxWF, lhsWF, rhsWF⟩ := (header_atbl_iff ctx h).mp wf
  obtain ⟨formals, body, args, lhs, result⟩ := (betaMatches_iff h.lhs h.rhs).mp matching
  have beta : Level1.level.Accepts ctx (node .betaReduction (.pequal h.lhs h.rhs))
      (.pequal h.lhs h.rhs) := by
    rw [lhs] at lhsWF ⊢
    exact beta_reduction lhsWF rhsWF result
  exact add_hypbox _ (hypbox_formed boxWF)
    (relation_from_pequal (common := none) (by simp) (mode_arity arity h.iffp)
      lhsWF rhsWF facts beta)

theorem if_witness {ctx : Context} {h condition selected : TraceHeader} {branch : IfBranch}
    {test result : Appeal} (arity : TraceArities ctx) (targetWF : h.atbl ctx = true)
    (testWF : condition.atbl ctx = true) (selectedWF : selected.atbl ctx = true)
    (matching : ifMatches h branch condition selected = true) (facts : branch.facts ctx h.iffp)
    (testOK : Level1.level.Accepts ctx test condition.formula)
    (selectedOK : Level1.level.Accepts ctx result selected.formula) :
    Level1.level.Accepts ctx (ifWitness h branch condition selected test result) h.formula := by
  simp only [ifMatches, Bool.and_eq_true, beq_iff_eq, and_assoc] at matching
  obtain ⟨testBox, selBox, testMode, selMode, testRhs, valueOk, lhs, rhs⟩ := matching
  obtain ⟨boxWF, lhsWF, _⟩ := (header_atbl_iff ctx h).mp targetWF
  have argWF := ((header_atbl_iff ctx condition).mp testWF).2.1
  obtain ⟨_, selectedLhsWF, selectedRhsWF⟩ := (header_atbl_iff ctx selected).mp selectedWF
  have commonWF := hypbox_formed boxWF
  let p := h.box.formula
  let arg := condition.lhs
  let a := selected.lhs
  let b := selected.rhs
  let mode := h.iffp
  let rel := relation mode a b
  have modeArity := mode_arity arity mode
  have relWF := relation_formed modeArity selectedLhsWF selectedRhsWF
  have branchOK : Level1.level.Accepts ctx result (under p rel) := by
    simpa [TraceHeader.formula, p, rel, mode, a, b, selBox, selMode] using selectedOK
  have eqTest : Level1.level.Accepts ctx test (under p (relation true arg branch.conditionRhs)) := by
    simpa [TraceHeader.formula, p, arg, testBox, testMode, testRhs] using testOK
  rw [TraceHeader.formula, lhs, rhs]
  cases branch with
  | nil other =>
    let root := ifTerm arg other a
    let goal := relation mode root b
    let testRel := relation true arg nilTerm
    let sigma : Substitution := [("X1", arg), ("Y1", other), ("Z1", a), ("Z2", b)]
    have rootWF : termAtbl ctx root = true := by simpa only [lhs, IfBranch.lhs] using lhsWF
    have otherWF := (if_term_atbl.mp rootWF).2.2.1
    have sigmaOK : substitutionOk sigma = true := by
      simp [sigma, substitutionOk, variableName, arg, a, b, term_syntax_of_atbl argWF,
        term_syntax_of_atbl otherWF, term_syntax_of_atbl selectedLhsWF,
        term_syntax_of_atbl selectedRhsWF]
    have goalWF := relation_formed modeArity rootWF selectedRhsWF
    have schemaWF : (ifSpecialcaseSchema mode false).wellFormed ctx.hasArity = true :=
      Bool.and_eq_true_iff.mpr ⟨relation_formed arity.iff rfl (show termAtbl ctx nilTerm = true from rfl),
        Bool.and_eq_true_iff.mpr ⟨relation_formed modeArity rfl rfl,
          relation_formed modeArity (if_term_atbl.mpr ⟨arity.ite, rfl, rfl, rfl⟩) rfl⟩⟩
    have rule : Level1.level.Accepts ctx (theoremInstance (ifSpecialcaseSchema mode false) sigma)
        (∼testRel ⋎ ∼rel ⋎ goal) :=
      checked_theoremInstance facts.1 schemaWF sigma sigmaOK
        (Bool.and_eq_true_iff.mpr ⟨relation_formed arity.iff argWF rfl,
          Bool.and_eq_true_iff.mpr ⟨relWF, goalWF⟩⟩)
    exact consume_checked p rel goal false branchOK
      (consume_checked p testRel (∼rel ⋎ goal) false eqTest (add_hypbox p commonWF rule))
  | truth other value =>
    let root := ifTerm arg a other
    let goal := relation mode root b
    let testRel := relation true arg (.quote value)
    let isNil := Formula.pequal (.quote value) nilTerm
    let sigma : Substitution :=
      [("X1", arg), ("X2", .quote value), ("Y1", a), ("Y2", b), ("Z1", other)]
    have rootWF : termAtbl ctx root = true := by simpa only [lhs, IfBranch.lhs] using lhsWF
    have otherWF := (if_term_atbl.mp rootWF).2.2.2
    have sigmaOK : substitutionOk sigma = true := by
      simp [sigma, substitutionOk, variableName, arg, a, b,
        show (Term.quote value).syntaxOk = true from rfl,
        term_syntax_of_atbl argWF, term_syntax_of_atbl otherWF, term_syntax_of_atbl selectedLhsWF,
        term_syntax_of_atbl selectedRhsWF]
    have goalWF := relation_formed modeArity rootWF selectedRhsWF
    have schemaWF : (ifSpecialcaseSchema mode true).wellFormed ctx.hasArity = true :=
      Bool.and_eq_true_iff.mpr ⟨relation_formed arity.iff rfl rfl,
        Bool.and_eq_true_iff.mpr ⟨rfl,
          Bool.and_eq_true_iff.mpr ⟨relation_formed modeArity rfl rfl,
            relation_formed modeArity (if_term_atbl.mpr ⟨arity.ite, rfl, rfl, rfl⟩) rfl⟩⟩⟩
    have rule : Level1.level.Accepts ctx (theoremInstance (ifSpecialcaseSchema mode true) sigma)
        (∼testRel ⋎ isNil ⋎ ∼rel ⋎ goal) :=
      checked_theoremInstance facts.1 schemaWF sigma sigmaOK
        (Bool.and_eq_true_iff.mpr ⟨relation_formed arity.iff argWF rfl,
          Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr ⟨relWF, goalWF⟩⟩⟩)
    have afterTest := consume_checked p testRel (isNil ⋎ ∼rel ⋎ goal) false eqTest
      (add_hypbox p commonWF rule)
    have different : value ≠ .nil := by simpa [IfBranch.valueOk] using valueOk
    have ⟨equalFact, notTFact⟩ := facts.2 rfl
    have nonNil := quote_non_nil arity.equal different equalFact notTFact
    exact consume_checked p rel goal false branchOK
      (consume_checked p isNil (∼rel ⋎ goal) true (add_hypbox p commonWF nonNil) afterTest)

theorem not_witness {ctx : Context} {h child : TraceHeader} {premise : Appeal}
    (arity : TraceArities ctx) (targetWF : h.atbl ctx = true) (childWF : child.atbl ctx = true)
    (matching : notMatches h child = true) (facts : NotFacts ctx h.iffp child.rhs)
    (premiseOK : Level1.level.Accepts ctx premise child.formula) :
    Level1.level.Accepts ctx (notWitness h child premise) h.formula := by
  simp only [notMatches, Bool.and_eq_true, beq_iff_eq, and_assoc] at matching
  obtain ⟨sameBox, mode, lhs, rhs⟩ := matching
  obtain ⟨boxWF, lhsWF, rhsWF⟩ := (header_atbl_iff ctx h).mp targetWF
  obtain ⟨_, xWF, yWF⟩ := (header_atbl_iff ctx child).mp childWF
  rw [lhs] at lhsWF
  rw [rhs] at rhsWF
  let p := h.box.formula
  let x := child.lhs
  let y := child.rhs
  let related := relation true x y
  let translated := Formula.pequal (notTerm x) (notTerm y)
  let sigma : Substitution := [("X", x), ("Y", y)]
  have commonWF := hypbox_formed boxWF
  have known : Level1.level.Accepts ctx premise (under p related) := by
    simpa [TraceHeader.formula, p, related, x, y, sameBox, mode] using premiseOK
  have sigmaOK : substitutionOk sigma = true := by
    simp [sigma, substitutionOk, variableName, x, y, term_syntax_of_atbl xWF,
      term_syntax_of_atbl yWF]
  have notYWF := not_term_atbl arity.not yWF
  have schemaWF : notCongruence.wellFormed ctx.hasArity = true :=
    Bool.and_eq_true_iff.mpr ⟨relation_formed arity.iff rfl rfl,
      pequal_formed (not_term_atbl arity.not rfl) (not_term_atbl arity.not rfl)⟩
  have rule : Level1.level.Accepts ctx (theoremInstance notCongruence sigma)
      (∼related ⋎ translated) :=
    checked_theoremInstance facts.2.1 schemaWF sigma sigmaOK
      (Bool.and_eq_true_iff.mpr ⟨relation_formed arity.iff xWF yWF, pequal_formed lhsWF notYWF⟩)
  let liftedProof := consume p related translated false premise
    (addHypbox p (theoremInstance notCongruence sigma))
  have lifted : Level1.level.Accepts ctx liftedProof (under p translated) :=
    consume_checked p related translated false known (add_hypbox p commonWF rule)
  apply (show ∀ {proof : Appeal},
      Level1.level.Accepts ctx proof (under p (.pequal (notTerm x) (notResult y))) →
        Level1.level.Accepts ctx (relationFromPequal p h.iffp (notTerm x) (notResult y) proof)
          h.formula from fun checked => by
    rw [TraceHeader.formula, lhs, rhs]
    exact relation_from_pequal commonWF (mode_arity arity h.iffp) lhsWF rhsWF facts.1 checked)
  show Level1.level.Accepts ctx _ _
  by_cases tCase : y = truthTerm
  · have ⟨notFact, tNotNil, trans⟩ := facts.2.2.1 tCase
    have tNotNilProof := checked_axiom tNotNil rfl
    have tWF : termAtbl ctx (notTerm truthTerm) = true := not_term_atbl arity.not rfl
    have specialized : Level1.level.Accepts ctx (theoremInstance notWhenNotNil [("X", truthTerm)])
        (.pequal truthTerm nilTerm ⋎ .pequal (notTerm truthTerm) nilTerm) :=
      checked_theoremInstance notFact
        (Bool.and_eq_true_iff.mpr ⟨rfl, pequal_formed (not_term_atbl arity.not rfl) rfl⟩)
        _ rfl (Bool.and_eq_true_iff.mpr ⟨rfl, pequal_formed tWF rfl⟩)
    have constant := consume_checked none (.pequal truthTerm nilTerm) _ true tNotNilProof specialized
    have first : Level1.level.Accepts ctx liftedProof (under p (.pequal (notTerm x) (notTerm truthTerm))) := by
      simpa only [translated, tCase] using lifted
    have step := transitive_pequal commonWF lhsWF tWF rfl trans first
      (add_hypbox p commonWF constant)
    have isT : child.rhs = truthTerm := tCase
    simpa only [notWitness, p, x, y, liftedProof, related, translated, sigma, isT, notResult,
      ite_true] using step
  · by_cases nilCase : y = nilTerm
    · have ⟨notFact, refl, trans⟩ := facts.2.2.2 nilCase
      have nilRefl := reflexive_instance (a := nilTerm) rfl refl
      have nilWF : termAtbl ctx (notTerm nilTerm) = true := not_term_atbl arity.not rfl
      have specialized : Level1.level.Accepts ctx (theoremInstance notWhenNil [("X", nilTerm)])
          (literal nilTerm ⋎ .pequal (notTerm nilTerm) truthTerm) :=
        checked_theoremInstance notFact
          (Bool.and_eq_true_iff.mpr ⟨rfl, pequal_formed (not_term_atbl arity.not rfl) rfl⟩)
          _ rfl (Bool.and_eq_true_iff.mpr ⟨rfl, pequal_formed nilWF rfl⟩)
      have constant := consume_checked none (.pequal nilTerm nilTerm) _ false nilRefl specialized
      have first : Level1.level.Accepts ctx liftedProof (under p (.pequal (notTerm x) (notTerm nilTerm))) := by
        simpa only [translated, nilCase] using lifted
      have step := transitive_pequal commonWF lhsWF nilWF rfl trans first
        (add_hypbox p commonWF constant)
      have isNil : child.rhs = nilTerm := nilCase
      have isNotT : ¬child.rhs = truthTerm := tCase
      simpa only [notWitness, p, x, y, liftedProof, related, translated, sigma, notResult,
        ite_eq_right isNotT, ite_eq_left isNil] using step
    · simpa only [notWitness, p, x, y, liftedProof, related, translated, sigma, notResult,
        ite_eq_right (show child.rhs ≠ truthTerm from tCase),
        ite_eq_right (show child.rhs ≠ nilTerm from nilCase)] using lifted

theorem negative_if_witness {ctx : Context} {h : TraceHeader} {arg : Term}
    (arity : TraceArities ctx) (targetWF : h.atbl ctx = true)
    (matching : negativeIfMatches h arg = true) (facts : NegativeIfFacts ctx h.iffp) :
    Level1.level.Accepts ctx (negativeIfWitness h arg) h.formula := by
  obtain ⟨boxWF, lhsWF, rhsWF⟩ := (header_atbl_iff ctx h).mp targetWF
  simp only [negativeIfMatches, Bool.and_eq_true, beq_iff_eq] at matching
  obtain ⟨lhs, rhs⟩ := matching
  rw [lhs] at lhsWF
  rw [rhs] at rhsWF
  have argWF := (if_term_atbl.mp lhsWF).2.1
  have defWF : definitionOfNot.wellFormed ctx.hasArity = true :=
    pequal_formed (not_term_atbl arity.not rfl) (if_term_atbl.mpr ⟨arity.ite, rfl, rfl, rfl⟩)
  have unfolded : Level1.level.Accepts ctx (axiomInstance definitionOfNot [("X", arg)])
      (.pequal (notTerm arg) (ifTerm arg nilTerm truthTerm)) :=
    checked_axiomInstance facts.2.1 defWF _
      (by simp [substitutionOk, variableName, term_syntax_of_atbl argWF]) (pequal_formed rhsWF lhsWF)
  have commuted := commute_pequal rhsWF lhsWF facts.2.2 unfolded
  rw [TraceHeader.formula, lhs, rhs]
  exact add_hypbox _ (hypbox_formed boxWF)
    (relation_from_pequal (common := none) (by simp) (mode_arity arity h.iffp)
      lhsWF rhsWF facts.1 commuted)

end Silmaril.Milawa.Level8.Proofs
