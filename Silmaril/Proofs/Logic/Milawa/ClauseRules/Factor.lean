module

public import Silmaril.Logic.Milawa.ClauseRules.Defs
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Builders.Prop
import Silmaril.Proofs.Logic.Milawa.Builders.Equality
import Silmaril.Proofs.Logic.Milawa.Builders.Substitution

public section

namespace Silmaril.Milawa.Builders.Proofs

open Level1 ClauseRules

local infixr:55 " ⋎ " => Formula.por
local infix:65 " ≐ " => Formula.pequal

variable {ctx : Context}

private theorem assignmentLeaves {assignment : Assignment} {tree : Disjunction}
    (h : assignmentDisjunction assignment = some tree) :
    tree.leaves = assignment.map bindingNegation := by
  cases assignment with
  | nil => contradiction
  | cons entry rest =>
    cases h
    exact disjunctionOfListLeaves _ _

private theorem bindingWellFormed {entry : Term × Bool}
    (wf : TermOK ctx entry.1) : FormulaOK ctx (bindingNegation entry) := by
  rcases entry with ⟨term, flag⟩
  cases flag <;> exact mkWfEq wf rfl

private theorem lookupMem {assignment : Assignment} {term : Term} {b : Bool}
    (h : assignment.lookup term = some b) : (term, b) ∈ assignment := by
  induction assignment with
  | nil => contradiction
  | cons entry rest ih =>
    obtain ⟨key, flag⟩ := entry
    simp only [List.lookup_cons] at h
    split at h
    · rename_i eq
      have same := eq_of_beq eq
      cases same
      cases h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private theorem assignedTrue {assignment : Assignment} {tree : Disjunction}
    {term : Term} (h : assignmentDisjunction assignment = some tree)
    (treeWf : FormulaOK ctx tree.formula) (bound : assignment.lookup term = some true) :
    Derives ctx (tree.formula ⋎ literal term) := by
  have member : (term ≐ nilTerm) ∈ tree.leaves := by
    rw [assignmentLeaves h]
    exact List.mem_map_of_mem (f := bindingNegation) (lookupMem bound)
  exact commute (implyFromLeaf tree treeWf member)

private theorem assignedFalse {assignment : Assignment} {tree : Disjunction}
    {term : Term} (h : assignmentDisjunction assignment = some tree)
    (treeWf : FormulaOK ctx tree.formula) (termWf : TermOK ctx term)
    (bound : assignment.lookup term = some false) :
    Derives ctx (tree.formula ⋎ (term ≐ nilTerm)) := by
  have member : literal term ∈ tree.leaves := by
    rw [assignmentLeaves h]
    exact List.mem_map_of_mem (f := bindingNegation) (lookupMem bound)
  exact commute (cut (schema (mkWfEq termWf rfl)) (implyFromLeaf tree treeWf member))

private theorem factorCallDerives (basis : FactorBasis ctx) (normal : NormalArities ctx)
    {assignment : Assignment} {tree : Disjunction} (h : assignmentDisjunction assignment = some tree)
    (treeWf : FormulaOK ctx tree.formula) (name : String) (args : Arguments)
    (wf : TermOK ctx (.call name args)) :
    Derives ctx (tree.formula ⋎ (.call name args ≐ factorCall assignment name args)) := by
  unfold factorCall
  split
  next a b c =>
    have argsWf := (Bool.and_eq_true_iff.mp wf).2
    have parts : TermOK ctx a ∧ TermOK ctx b ∧ TermOK ctx c := by
      simpa only [Arguments.wellFormed, Bool.and_eq_true, Bool.and_true] using argsWf
    obtain ⟨ha, hb, hc⟩ := parts
    cases bound : assignment.lookup a with
    | none => exact expand treeWf (reflexivity basis.toEqualityBasis wf)
    | some flag =>
      cases flag with
      | false =>
        exact contextualMP (assignedFalse h treeWf ha bound)
          (expand treeWf (ifNilInstance basis.ifNil normal.ifArity ha hb hc))
      | true =>
        exact contextualMPNeg (assignedTrue h treeWf bound)
          (expand treeWf (ifNotNilInstance basis.ifNotNil normal.ifArity ha hb hc))
  next => exact expand treeWf (reflexivity basis.toEqualityBasis wf)

mutual
  private theorem factorTermDerives (basis : FactorBasis ctx) (normal : NormalArities ctx)
      {assignment : Assignment} {tree : Disjunction}
      (h : assignmentDisjunction assignment = some tree) (treeWf : FormulaOK ctx tree.formula)
      (term : Term) (wf : TermOK ctx term) :
      Derives ctx (tree.formula ⋎ (term ≐ factor assignment term)) := by
    cases term with
    | var | quote => exact expand treeWf (reflexivity basis.toEqualityBasis wf)
    | call name args =>
      have localWf : (functionName name && ctx.hasArity name args.length) = true ∧
          args.wellFormed ctx.hasArity (fun _ => true) = true := Bool.and_eq_true_iff.mp wf
      have checks := Bool.and_eq_true_iff.mp localWf.1
      have argProofs := factorArgsDerive basis normal h treeWf args localWf.2
      have congr := congrCall name checks.1 checks.2 argProofs treeWf
      have factoredWf := (wfEq (wfOr (derives_wellFormed congr)).2).2
      exact contextualTransitivity basis.toEqualityBasis congr
        (factorCallDerives basis normal h treeWf name (factorArgs assignment args) factoredWf)
    | lambda formals body actuals =>
      simp only [TermOK, Term.wellFormed, Bool.and_eq_true, beq_iff_eq] at wf
      let base := basis.toEqualityBasis
      have args := factorArgsDerive basis normal h treeWf actuals wf.2
      have bodyEq := dualTerm base treeWf body wf.1.2
        (fun name nameOk _ => zipEquated base treeWf args formals name nameOk)
      exact congrLambdaFromBody base wf.1.1.1.1 wf.1.1.1.2 wf.1.1.2 wf.1.2 args bodyEq

  private theorem factorArgsDerive (basis : FactorBasis ctx) (normal : NormalArities ctx)
      {assignment : Assignment} {tree : Disjunction}
      (h : assignmentDisjunction assignment = some tree) (treeWf : FormulaOK ctx tree.formula)
      (args : Arguments) (wf : args.wellFormed ctx.hasArity (fun _ => true) = true) :
      EqArgs ctx tree.formula args (factorArgs assignment args) := by
    cases args with
    | nil => exact .nil
    | cons a rest =>
      have checks := Bool.and_eq_true_iff.mp wf
      exact .cons (factorTermDerives basis normal h treeWf a checks.1)
        (factorArgsDerive basis normal h treeWf rest checks.2)
end

/-- The guard's claim uses a nonempty assignment and source order. -/
theorem factorFormulaShape {term : Term} {assignment : Assignment} {claim : Formula} :
    factorFormula term assignment = some claim ↔
      ∃ entry rest, assignment = entry :: rest ∧
        Formula.por (Level1.disjoin (bindingNegation entry) (rest.map bindingNegation))
          (.pequal term (factor assignment term)) = claim := by
  cases assignment with
  | nil =>
    constructor
    · intro impossible
      contradiction
    · rintro ⟨_, _, impossible, _⟩
      contradiction
  | cons entry rest =>
    constructor
    · intro checked
      exact ⟨entry, rest, rfl, by simpa only [factorFormula, assignmentDisjunction,
        Option.map_some, Option.some.injEq, disjunctionOfListFormula] using checked⟩
    · rintro ⟨head, tail, same, claimEq⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj same
      simpa only [factorFormula, assignmentDisjunction, Option.map_some, Option.some.injEq,
        disjunctionOfListFormula] using claimEq

theorem factorCheckDerives (basis : FactorBasis ctx) (normal : NormalArities ctx)
    {method : String} {claim : Formula} {children : List Formula} {extras : Option FactorExtras}
    (accepted : factorCheck ctx method claim children extras = true) : Derives ctx claim := by
  cases extras with
  | none => simp [factorCheck] at accepted
  | some e =>
    simp only [factorCheck, Bool.and_eq_true, decide_eq_true_eq] at accepted
    obtain ⟨_, termWf, formula⟩ := accepted
    unfold factorFormula at formula
    obtain ⟨tree, assigned, rfl⟩ := Option.map_eq_some_iff.1 formula
    have treeWf : FormulaOK ctx tree.formula := by
      apply wellFormedOfLeaves
      intro f member
      rw [assignmentLeaves assigned] at member
      obtain ⟨entry, mem, rfl⟩ := List.mem_map.1 member
      exact bindingWellFormed (List.all_eq_true.1 termWf.2 entry mem)
    exact factorTermDerives basis normal assigned treeWf e.term termWf.1

end Silmaril.Milawa.Builders.Proofs
