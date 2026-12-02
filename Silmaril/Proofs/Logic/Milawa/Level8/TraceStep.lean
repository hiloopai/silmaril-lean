module

public import Silmaril.Logic.Milawa.Level8.TraceStep.Defs
public import Silmaril.Logic.Milawa.Level8.Inference.Thms
import all Silmaril.Logic.Milawa.Level8.TraceStep.Defs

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
  simp only [WeakeningStep.sourceGuard, Bool.and_eq_true, beq_iff_eq, and_assoc] at guard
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
  simp only [TransitivityStep.sourceGuard, Bool.and_eq_true, beq_iff_eq, and_assoc] at guard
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

end Silmaril.Milawa.Level8.Proofs
