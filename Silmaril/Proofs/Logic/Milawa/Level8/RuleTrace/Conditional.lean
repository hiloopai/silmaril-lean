module

public import Silmaril.Logic.Milawa.Level8.RuleTrace.Conditional.Defs
public import Silmaril.Logic.Milawa.Level8.RuleTrace.Thms
public import Silmaril.Logic.Milawa.Level8.TraceStep.Thms
public import Silmaril.Logic.Milawa.Level8.Inference.Thms
import all Silmaril.Logic.Milawa.Level8.Inference.Defs

public section

namespace Silmaril.Milawa.Level8.RuleTrace.ConditionalProofs

open Inference
open Level1 (Appeal)
local infixr:65 " ⋎ " => Formula.por
local prefix:75 "∼" => Formula.pnot

private theorem headers_match (box : Hypbox) (hyps : List Term) (children : List TraceHeader) :
    children = hyps.map (hypothesisHeader box) ↔
      children.map TraceHeader.lhs = hyps ∧
        ∀ child ∈ children, child.box = box ∧ child.iffp = true ∧ child.rhs = truthTerm := by
  induction hyps generalizing children with
  | nil => cases children <;> simp
  | cons hyp rest ih =>
    cases children with
    | nil => simp
    | cons child tail =>
      simp only [List.map_cons, List.cons.injEq, List.forall_mem_cons, ih]
      constructor
      · rintro ⟨rfl, order, fields⟩
        exact ⟨⟨rfl, order⟩, ⟨rfl, rfl, rfl⟩, fields⟩
      · rintro ⟨⟨lhs, order⟩, ⟨sameBox, mode, rhs⟩, fields⟩
        refine ⟨?_, order, fields⟩
        cases child
        simp_all [hypothesisHeader]

theorem headers_match_iff (step : ConditionalStep) :
    step.children = step.expectedChildren ↔
      step.children.map TraceHeader.lhs = step.app.hypotheses ∧
        ∀ child ∈ step.children, child.box = step.app.target.box ∧ child.iffp = true ∧ child.rhs = truthTerm :=
  headers_match step.app.target.box step.app.hypotheses step.children

private theorem hypothesisWitness_accepted {ctx : Context} {common : Option Formula}
    {term : Term} {proof : Appeal}
    (box : ∀ f ∈ common.toList, f.wellFormed ctx.hasArity = true)
    (arity : ctx.hasArity "IFF" 2 = true) (notArity : ctx.hasArity "NOT" 1 = true)
    (fact : hypothesisSchema ∈ ctx.theorems) (formed : termAtbl ctx term = true)
    (given : Level1.level.Accepts ctx proof (under common (relation true term truthTerm))) :
    Level1.level.Accepts ctx (hypothesisWitness common term proof)
      (under common (.pequal (notTerm term) nilTerm)) := by
  let claim := relation true term truthTerm
  let premise := Formula.pequal (notTerm term) nilTerm
  have rule : Level1.level.Accepts ctx (theoremInstance hypothesisSchema [("X", term)])
      (∼claim ⋎ premise) :=
    checked_theoremInstance fact
      (Bool.and_eq_true_iff.mpr ⟨relation_formed (iffp := true) arity rfl rfl,
        pequal_formed (not_atbl notArity rfl) rfl⟩) _
      (by simp [substitutionOk, variableName, term_syntax_of_atbl formed])
      (Bool.and_eq_true_iff.mpr ⟨relation_formed (iffp := true) arity formed rfl,
        pequal_formed (not_atbl notArity formed) rfl⟩)
  exact consume_checked common claim premise false given (add_hypbox common box rule)

private theorem discharge_accepted {ctx : Context} {box : Hypbox} {claim : Formula}
    {hyps : List Term} {proofs : List Appeal} {ruleProof : Appeal}
    (boxWF : ∀ f ∈ box.formula.toList, f.wellFormed ctx.hasArity = true)
    (formed : ∀ t ∈ hyps, termAtbl ctx t = true)
    (facts : hyps ≠ [] →
      ctx.hasArity "IFF" 2 = true ∧ ctx.hasArity "NOT" 1 = true ∧ hypothesisSchema ∈ ctx.theorems)
    (claims : proofs.map Appeal.claim = (hyps.map (hypothesisHeader box)).map TraceHeader.formula)
    (forest : Appeal.checkForest ctx proofs = true)
    (given : Level1.level.Accepts ctx ruleProof (under box.formula (ruleClause hyps claim))) :
    ∃ proof, dischargeHypotheses box.formula claim ruleProof hyps proofs = some proof ∧
      Level1.level.Accepts ctx proof (under box.formula claim) := by
  induction hyps generalizing proofs ruleProof with
  | nil =>
    cases proofs with
    | nil => exact ⟨ruleProof, rfl, given⟩
    | cons _ _ => simp at claims
  | cons first rest ih =>
    cases proofs with
    | nil => simp at claims
    | cons head tail =>
      have ⟨arity, notArity, fact⟩ := facts (by simp)
      have ⟨headClaim, tailClaims⟩ := List.cons.inj claims
      have ⟨checked, tailChecked⟩ := Bool.and_eq_true_iff.mp forest
      have firstAccepted : Level1.level.Accepts ctx head (under box.formula (relation true first truthTerm)) :=
        Level1.accepts_iff.mpr ⟨checked, headClaim⟩
      have premise := hypothesisWitness_accepted boxWF arity notArity fact (formed first (by simp)) firstAccepted
      have next := consume_checked box.formula (.pequal (notTerm first) nilTerm) (ruleClause rest claim)
        false premise given
      obtain ⟨proof, built, accepted⟩ :=
        ih (fun t m => formed t (List.mem_cons_of_mem _ m)) (fun _ => ⟨arity, notArity, fact⟩)
          tailClaims tailChecked next
      exact ⟨proof, by simpa only [dischargeHypotheses] using built, accepted⟩

theorem reconstruct_accepted {ctx : Context} {step : ConditionalStep} {proofs : List Appeal}
    (guard : step.sourceGuard ctx = true) (facts : step.HypothesisFacts ctx)
    (children : step.OrderedChildren ctx proofs) :
    ∃ proof, step.reconstruct proofs = some proof ∧
      Level1.level.Accepts ctx proof (under step.app.target.box.formula step.app.nonNilClaim) := by
  simp only [ConditionalStep.sourceGuard, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at guard
  obtain ⟨⟨app, headers⟩, childWF⟩ := guard
  obtain ⟨fields, env, targetWF⟩ := (step.app.sourceGuard_iff ctx).mp app
  have hypWF : ∀ t ∈ step.app.hypotheses, termAtbl ctx t = true := by
    intro t mem
    have childMem : hypothesisHeader step.app.target.box t ∈ step.children := by
      rw [headers]
      exact List.mem_map.mpr ⟨t, mem, rfl⟩
    exact ((header_atbl_iff ctx _).mp (childWF _ childMem)).2.1
  have notArity (nonempty : step.app.rule.hyps ≠ []) : ctx.hasArity "NOT" 1 = true :=
    (facts (by simpa [Application.hypotheses] using nonempty)).2.1
  have instanceProof := step.app.instance_accepted fields env targetWF notArity hypWF
  have boxWF := hypbox_formed ((header_atbl_iff ctx _).mp targetWF).1
  have claims := children.1
  rw [headers] at claims
  exact discharge_accepted boxWF hypWF facts claims children.2
    (add_hypbox _ boxWF instanceProof)

theorem compile_accepted {ctx : Context} {step : ConditionalStep} {proofs : List Appeal}
    (guard : step.sourceGuard ctx = true) (facts : step.HypothesisFacts ctx)
    (output : step.app.OutputFacts ctx) (children : step.OrderedChildren ctx proofs) :
    ∃ proof, step.compile proofs = some proof ∧ Level1.level.Accepts ctx proof step.app.target.formula := by
  obtain ⟨reconstructed, built, accepted⟩ := reconstruct_accepted guard facts children
  have app : step.app.sourceGuard ctx = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guard).1).1
  obtain ⟨fields, env, targetWF⟩ := (step.app.sourceGuard_iff ctx).mp app
  exact ⟨step.app.finish reconstructed, by simp [ConditionalStep.compile, built],
    step.app.finish_accepted fields env targetWF output accepted⟩

end Silmaril.Milawa.Level8.RuleTrace.ConditionalProofs
