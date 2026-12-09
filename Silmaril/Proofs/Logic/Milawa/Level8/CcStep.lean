module

public import Silmaril.Logic.Milawa.Level8.Witness.Defs
public import Silmaril.Logic.Milawa.Level8.Inference.Thms
public import Silmaril.Logic.Milawa.Level8.TraceStep.Thms
public import Silmaril.Logic.Milawa.RulePremises.Thms
import Silmaril.Proofs.Logic.Milawa.Level8
import Silmaril.Logic.Milawa.Level8.ObviousTerm.Thms
import all Silmaril.Logic.Milawa.Level8.Witness.Defs
import all Silmaril.Logic.Milawa.Level8.Inference.Defs
import all Silmaril.Logic.Milawa.Level8.TraceStep.Defs

public section

namespace Silmaril.Milawa.Level8.Proofs

open Level1 (Appeal)
open Inference

local infixr:65 " ⋎ " => Formula.por
local prefix:75 "∼" => Formula.pnot

private theorem disjoin_clause_left (f : Formula) (terms : List Term) :
    Level1.disjoin f (terms.map literal) =
      match clause terms with | none => f | some p => f ⋎ p := by
  cases terms <;> rfl

private theorem disjoined_contraction {ctx : Context} {p a : Formula} {proof : Appeal}
    (accepted : Level1.level.Accepts ctx proof (p ⋎ a ⋎ a)) :
    Level1.level.Accepts ctx (disjoinedContraction p a proof) (p ⋎ a) := by
  have wf := wellFormed_of_accepts accepted
  have pWF : p.wellFormed ctx.hasArity = true := (Bool.and_eq_true_iff.mp wf).1
  exact contraction (associativity (expansion pWF (commutativity (associativity accepted))))

private theorem swap_right {ctx : Context} {p a b : Formula} {proof : Appeal}
    (accepted : Level1.level.Accepts ctx proof (p ⋎ a ⋎ b)) :
    Level1.level.Accepts ctx (swapRight p a b proof) (p ⋎ b ⋎ a) := by
  have wf := wellFormed_of_accepts accepted
  have ⟨aWF, bWF⟩ := Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp wf).2 : (a ⋎ b).wellFormed ctx.hasArity = true)
  have proof1 := associativity accepted
  have proof2 := associativity (expansion aWF proof1)
  have proof3 := associativity (commutativity proof2)
  have proof4 := commutativity (associativity proof3)
  have proof5 := associativity (associativity (expansion bWF proof4))
  exact disjoined_contraction (commutativity proof5)

private theorem derive_original {ctx : Context} {step : CcStep} {proof : Appeal}
    (accepted : Level1.level.Accepts ctx proof (under step.box.formula (literal step.term))) :
    Level1.level.Accepts ctx (deriveOriginal step proof) step.originalGoal := by
  rw [CcStep.originalGoal, disjoin_clause_left]
  cases hl : clause step.box.left <;> cases hr : clause step.box.right
  all_goals simp only [Hypbox.formula, hl, hr, under] at accepted
  · simpa only [deriveOriginal, hl, hr] using accepted
  · simpa only [deriveOriginal, hl, hr] using commutativity accepted
  · simpa only [deriveOriginal, hl, hr] using commutativity accepted
  · simpa only [deriveOriginal, hl, hr] using associativity (commutativity accepted)

private theorem regroup_residual {ctx : Context} {box : Hypbox} {term : Term} {proof : Appeal}
    (accepted : Level1.level.Accepts ctx proof
      (under (clause box.left) (Level1.disjoin (literal term) (box.right.map literal)))) :
    Level1.level.Accepts ctx (regroupResidual box (literal term) proof)
      (under box.formula (literal term)) := by
  rw [disjoin_clause_left] at accepted
  cases hl : clause box.left <;> cases hr : clause box.right
  all_goals simp only [Hypbox.formula, regroupResidual, hl, hr, under] at accepted ⊢
  · exact accepted
  · exact commutativity accepted
  · exact accepted
  · exact associativity (swap_right accepted)

private theorem iff_term_formed {ctx : Context} {term : Term}
    (arity : ctx.hasArity "IFF" 2 = true) (wf : termAtbl ctx term = true) :
    termAtbl ctx (iffTerm term truthTerm) = true :=
  (Bool.and_eq_true_iff.mp (relation_formed (iffp := true) arity wf
    (show termAtbl ctx truthTerm = true from rfl))).1

private theorem substitute_iff {ctx : Context} {common : Option Formula} {lhs rhs : Term}
    {rhsProof relationProof : Appeal}
    (commonWF : ∀ p ∈ common.toList, p.wellFormed ctx.hasArity = true)
    (arity : ctx.hasArity "IFF" 2 = true) (lhsWF : termAtbl ctx lhs = true)
    (rhsWF : termAtbl ctx rhs = true) (facts : LiteralSubstitutionFacts ctx)
    (rhsOK : Level1.level.Accepts ctx rhsProof (under common (literal rhs)))
    (relationOK : Level1.level.Accepts ctx relationProof (under common (relation true lhs rhs))) :
    Level1.level.Accepts ctx (substituteIff common lhs rhs rhsProof relationProof)
      (under common (literal lhs)) := by
  let rhsIff := relation true rhs truthTerm
  let lhsIff := relation true lhs truthTerm
  let lhsRhs := relation true lhs rhs
  let nilIff := Formula.pequal (iffTerm lhs truthTerm) nilTerm
  have tWF : termAtbl ctx truthTerm = true := rfl
  have rhsIffWF := relation_formed (iffp := true) arity rhsWF tWF
  have lhsIffWF := relation_formed (iffp := true) arity lhsWF tWF
  have varIffWF := relation_formed (iffp := true) arity (show termAtbl ctx (.var "X") = true from rfl) tWF
  have rhsSigma : substitutionOk [("X", rhs)] = true := by
    simp [substitutionOk, variableName, term_syntax_of_atbl rhsWF]
  have lhsSigma : substitutionOk [("X", lhs)] = true := by
    simp [substitutionOk, variableName, term_syntax_of_atbl lhsWF]
  have introRule : Level1.level.Accepts ctx (theoremInstance iffTWhenNotNil [("X", rhs)])
      (.pequal rhs nilTerm ⋎ rhsIff) :=
    checked_theoremInstance facts.iffTWhenNotNil (Bool.and_eq_true_iff.mpr ⟨rfl, varIffWF⟩)
      _ rhsSigma (Bool.and_eq_true_iff.mpr ⟨pequal_formed rhsWF rfl, rhsIffWF⟩)
  have rhsIffOK := consume_checked common (.pequal rhs nilTerm) rhsIff true rhsOK
    (add_hypbox common commonWF introRule)
  have transSchema : transitivityOfIff.wellFormed ctx.hasArity = true :=
    Bool.and_eq_true_iff.mpr ⟨relation_formed arity rfl rfl,
      Bool.and_eq_true_iff.mpr ⟨relation_formed arity rfl rfl, relation_formed arity rfl rfl⟩⟩
  let sigma : Substitution := [("X", lhs), ("Y", rhs), ("Z", truthTerm)]
  have sigmaOK : substitutionOk sigma = true := by
    simp [sigma, substitutionOk, variableName, term_syntax_of_atbl lhsWF,
      term_syntax_of_atbl rhsWF, show truthTerm.syntaxOk = true from rfl]
  have transRule : Level1.level.Accepts ctx (theoremInstance transitivityOfIff sigma)
      (∼lhsRhs ⋎ ∼rhsIff ⋎ lhsIff) :=
    checked_theoremInstance facts.transitivity transSchema sigma sigmaOK
      (Bool.and_eq_true_iff.mpr ⟨relation_formed arity lhsWF rhsWF,
        Bool.and_eq_true_iff.mpr ⟨rhsIffWF, lhsIffWF⟩⟩)
  have transResult := consume_checked common lhsRhs (∼rhsIff ⋎ lhsIff) false relationOK
    (add_hypbox common commonWF transRule)
  have lhsIffOK := consume_checked common rhsIff lhsIff false rhsIffOK transResult
  have lhsIffTermWF := iff_term_formed arity lhsWF
  have lhsNonNil := not_nil_from_t commonWF lhsIffTermWF facts.notTOrNotNil lhsIffOK
  have reverseRule : Level1.level.Accepts ctx (theoremInstance iffTWhenNil [("X", lhs)])
      (literal lhs ⋎ nilIff) :=
    checked_theoremInstance facts.iffTWhenNil
      (Bool.and_eq_true_iff.mpr ⟨rfl, pequal_formed (iff_term_formed arity rfl) rfl⟩)
      _ lhsSigma
      (Bool.and_eq_true_iff.mpr ⟨pequal_formed lhsWF rfl, pequal_formed lhsIffTermWF rfl⟩)
  exact consume_checked common nilIff (literal lhs) true lhsNonNil
    (add_hypbox common commonWF (commutativity reverseRule))

theorem transport_residual {ctx : Context} {step : CcStep} {rhs : Term}
    {related residual : Appeal} (arity : ctx.hasArity "IFF" 2 = true)
    (lhsWF : termAtbl ctx step.term = true) (rhsWF : termAtbl ctx rhs = true)
    (boxWF : step.box.atbl ctx = true) (facts : LiteralSubstitutionFacts ctx)
    (relationOK : Level1.level.Accepts ctx related
      (under step.box.formula (relation true step.term rhs)))
    (residualOK : Level1.level.Accepts ctx residual (under (clause step.box.left)
      (Level1.disjoin (literal rhs) (step.box.right.map literal)))) :
    Level1.level.Accepts ctx (step.transportResidual rhs related residual) step.originalGoal :=
  derive_original (substitute_iff (hypbox_formed boxWF) arity lhsWF rhsWF facts
    (regroup_residual residualOK) relationOK)

private theorem rewrite_step {ctx : Context} {step : CcStep} {residual : Option Appeal}
    {forced : List Appeal} (guard : step.guard ctx = true) (arity : TraceArities ctx)
    (facts : step.rewriteFacts ctx)
    (residualClaim : residual.map Appeal.claim = step.residualGoal)
    (residualChecked : ∀ p ∈ residual.toList, p.checkTree ctx = true)
    (forcedChecked : ∀ p ∈ forced, p.checkTree ctx = true)
    (forcedAvailable : ∀ f ∈ step.forcedGoals, f ∈ forced.map Appeal.claim) :
    ∃ proof, ccstepWitness ctx step residual forced = some proof ∧
      Level1.level.Accepts ctx proof step.originalGoal := by
  cases evidence : step.evidence with
  | contradiction trace =>
    simp [CcStep.rewriteFacts, evidence] at facts
  | rewrite trace =>
    simp only [CcStep.guard, evidence, Bool.and_eq_true, beq_iff_eq, and_assoc] at guard
    obtain ⟨_, boxWF, mode, lhs, box, traceGuard⟩ := guard
    have ⟨traceFacts, substFacts, obviousFacts⟩ := show
        trace.contextFacts ctx ∧ LiteralSubstitutionFacts ctx ∧
          (obvious trace.header.rhs = true → ObviousFacts ctx trace.header.rhs) by
      simpa only [CcStep.rewriteFacts, evidence] using facts
    obtain ⟨relationProof, compiled, relationOK⟩ := compile_accepted traceGuard arity
      traceFacts forcedChecked (by simpa only [CcStep.forcedGoals, evidence] using forcedAvailable)
    let common := step.box.formula
    let rhs := literal trace.header.rhs
    let rhsCandidate := if obvious trace.header.rhs then
      some (addHypbox common (obviousWitness trace.header.rhs))
      else residual.map (regroupResidual step.box rhs)
    have commonWF := hypbox_formed boxWF
    have ⟨_, lhsWF, rhsWF⟩ := (header_atbl_iff ctx trace.header).mp (guard_header traceGuard)
    have related : Level1.level.Accepts ctx relationProof
        (under common (relation true trace.header.lhs trace.header.rhs)) := by
      simpa only [Trace.formula, TraceHeader.formula, box, mode] using relationOK
    obtain ⟨rhsProof, rhsFound, rhsOK⟩ :
        ∃ p, rhsCandidate = some p ∧ Level1.level.Accepts ctx p (under common rhs) := by
      by_cases obviousRhs : obvious trace.header.rhs = true
      · have accepted : Level1.level.Accepts ctx (obviousWitness trace.header.rhs) rhs :=
          obvious_witness_accepted arity.equal obviousRhs rhsWF (obviousFacts obviousRhs)
        exact ⟨_, by simp [rhsCandidate, obviousRhs], add_hypbox common commonWF accepted⟩
      · simp only [CcStep.residualGoal, evidence, Bool.false_eq_true, obviousRhs,
          ite_false] at residualClaim
        cases residual with
        | none => simp at residualClaim
        | some proof =>
          have claim : proof.claim = under (clause step.box.left)
              (Level1.disjoin rhs (step.box.right.map literal)) := by simpa using residualClaim
          have checked := Level1.accepts_iff.mpr ⟨residualChecked proof (by simp), claim⟩
          exact ⟨_, by simp [rhsCandidate, obviousRhs, rhs], regroup_residual checked⟩
    have stepOK := substitute_iff commonWF arity.iff lhsWF rhsWF substFacts rhsOK related
    refine ⟨deriveOriginal step (substituteIff common trace.header.lhs trace.header.rhs rhsProof
      relationProof), ?_, derive_original (by simpa only [lhs] using stepOK)⟩
    unfold ccstepWitness
    rw [evidence]
    change (do
      let related ← trace.compile ctx forced
      let right ← rhsCandidate
      return deriveOriginal step (substituteIff common trace.header.lhs trace.header.rhs right related))
      = some _
    rw [compiled]
    change rhsCandidate.bind _ = some _
    rw [rhsFound]
    rfl

private def headFacts (ctx : Context) (step : CcStep) : Prop :=
  match step.evidence with
  | .rewrite _ => step.rewriteFacts ctx
  | .contradiction trace => CcStepContradictionFacts ctx step.box trace

private theorem head_accepted {ctx : Context} {step : CcStep} {residual : Option Appeal}
    {forced : List Appeal} (guard : step.guard ctx = true) (arity : TraceArities ctx)
    (facts : headFacts ctx step)
    (residualClaim : residual.map Appeal.claim = step.residualGoal)
    (residualChecked : ∀ p ∈ residual.toList, p.checkTree ctx = true)
    (forcedChecked : ∀ p ∈ forced, p.checkTree ctx = true)
    (forcedAvailable : ∀ f ∈ step.forcedGoals, f ∈ forced.map Appeal.claim) :
    ∃ proof, ccstepWitness ctx step residual forced = some proof ∧
      Level1.level.Accepts ctx proof step.originalGoal := by
  cases step with
  | mk term box evidence =>
    cases evidence with
    | rewrite trace =>
      exact rewrite_step guard arity facts residualClaim residualChecked forcedChecked forcedAvailable
    | contradiction trace =>
      obtain ⟨proof, built, accepted⟩ := ccstep_contradiction_witness guard facts
      exact ⟨proof, by simpa only [ccstepWitness] using built, accepted⟩

private theorem fold_accepted {ctx : Context} {forced : List Appeal} {first : CcStep}
    {rest : List CcStep} {head : Appeal} (arity : TraceArities ctx)
    (compatible : CompatibleFrom first.originalGoal rest)
    (guards : ∀ step ∈ rest, step.guard ctx = true)
    (facts : ∀ step ∈ rest, step.rewriteFacts ctx)
    (headOK : Level1.level.Accepts ctx head first.originalGoal)
    (forcedChecked : ∀ p ∈ forced, p.checkTree ctx = true)
    (available : ∀ step ∈ rest, ∀ f ∈ step.forcedGoals, f ∈ forced.map Appeal.claim) :
    ∃ proof, foldSteps ctx forced head rest = some proof ∧
      Level1.level.Accepts ctx proof (rest.getLast?.getD first).originalGoal := by
  induction rest generalizing first head with
  | nil => exact ⟨head, rfl, headOK⟩
  | cons step tail ih =>
    cases compatible with
    | cons residualEq tailCompatible =>
      obtain ⟨headCheck, headClaim⟩ := Level1.accepts_iff.mp headOK
      have residualClaim : (some head).map Appeal.claim = step.residualGoal :=
        congrArg some headClaim |>.trans residualEq.symm
      obtain ⟨next, found, nextOK⟩ := rewrite_step (guards step (by simp)) arity
        (facts step (by simp)) residualClaim
        (by
          intro p mem
          have eq : p = head := by simpa using mem
          exact eq.symm ▸ headCheck)
        forcedChecked (available step (by simp))
      obtain ⟨proof, folded, accepted⟩ := ih tailCompatible
        (fun s m => guards s (List.mem_cons_of_mem _ m)) (fun s m => facts s (List.mem_cons_of_mem _ m))
        nextOK (fun s m => available s (List.mem_cons_of_mem _ m))
      refine ⟨proof, by simp [foldSteps, found, folded], ?_⟩
      cases tail <;> exact accepted

private theorem split_check {ctx : Context} (premises : RulePremises Formula) (children : List Appeal)
    (checked : Appeal.checkForest ctx children = true) :
    (∀ p ∈ (premises.split children).1.toList, p.checkTree ctx = true) ∧
      (∀ p ∈ (premises.split children).2, p.checkTree ctx = true) := by
  have all := checked_of_mem checked
  cases premises with
  | mk residual forced =>
    cases residual with
    | none => exact ⟨by simp [RulePremises.split], all⟩
    | some _ =>
      cases children with
      | nil => simp [RulePremises.split]
      | cons child children =>
        exact ⟨fun p mem => all p (by simp_all [RulePremises.split]),
          fun p mem => all p (List.mem_cons_of_mem _ mem)⟩

theorem compile_ccsteps_spec {ctx : Context} {first : CcStep} {rest : List CcStep}
    {children : List Appeal} {proof : Appeal}
    (compiled : compileCcsteps ctx first rest children = some proof) :
    children.map Appeal.claim = (ccstepPremises first rest).ordered ∧
      Appeal.checkForest ctx children = true ∧
      Level1.level.Accepts ctx proof (rest.getLast?.getD first).originalGoal := by
  have ⟨guard, checked, accepted⟩ := lower_spec compiled
  obtain ⟨_, _, _, _, _, _, ordered⟩ :=
    (ccsteps_guard_iff (ccstepsAppeal first rest children) ctx first rest rfl).mp guard
  exact ⟨ordered, checked, accepted⟩

theorem ccsteps_ordered_of_guard {ctx : Context} {first : CcStep} {rest : List CcStep}
    {children : List Appeal}
    (guard : (ccstepsAppeal first rest children).sourceGuard ctx = true) :
    children.map Appeal.claim = (ccstepPremises first rest).ordered :=
  ((ccsteps_guard_iff (ccstepsAppeal first rest children) ctx first rest rfl).mp guard).2.2.2.2.2.2

private theorem candidate_ccsteps_from_head_guard {ctx : Context} {first : CcStep} {rest : List CcStep}
    {children : List Appeal}
    (guard : (ccstepsAppeal first rest children).sourceGuard ctx = true)
    (arity : TraceArities ctx) (firstFacts : headFacts ctx first)
    (restFacts : ∀ step ∈ rest, step.rewriteFacts ctx)
    (checked : Appeal.checkForest ctx children = true) :
    ∃ proof, (ccstepsAppeal first rest children).candidate ctx = some proof ∧
      Level1.level.Accepts ctx proof (rest.getLast?.getD first).originalGoal := by
  obtain ⟨_, _, firstOK, restOK, compatible, _, ordered⟩ :=
    (ccsteps_guard_iff (ccstepsAppeal first rest children) ctx first rest rfl).mp guard
  let premises := ccstepPremises first rest
  let split := premises.split children
  have ⟨residual, forced⟩ := premises.split_claims Appeal.claim children ordered
  have ⟨residualOK, forcedOK⟩ := split_check premises children checked
  have covered (step : CcStep) (member : step ∈ first :: rest)
      (f : Formula) (needed : f ∈ step.forcedGoals) : f ∈ split.2.map Appeal.claim := by
    rw [show split.2.map Appeal.claim = premises.forced from forced]
    exact forced_mem first rest member needed
  obtain ⟨head, headFound, headOK⟩ := head_accepted firstOK arity firstFacts
    residual residualOK forcedOK (covered first (by simp))
  obtain ⟨proof, folded, accepted⟩ := fold_accepted arity compatible restOK restFacts
    headOK forcedOK (fun step member => covered step (List.mem_cons_of_mem _ member))
  have candidate : (ccstepsAppeal first rest children).candidate ctx = some proof := by
    unfold RuleAppeal.candidate
    rw [guard]
    change (do
      let initial ← ccstepWitness ctx first split.1 split.2
      foldSteps ctx split.2 initial rest) = some proof
    rw [show ccstepWitness ctx first split.1 split.2 = some head from headFound]
    exact folded
  exact ⟨proof, candidate, accepted⟩

private theorem compile_ccsteps_from_head_guard {ctx : Context} {first : CcStep} {rest : List CcStep}
    {children : List Appeal}
    (guard : (ccstepsAppeal first rest children).sourceGuard ctx = true)
    (arity : TraceArities ctx) (firstFacts : headFacts ctx first)
    (restFacts : ∀ step ∈ rest, step.rewriteFacts ctx)
    (checked : Appeal.checkForest ctx children = true) :
    ∃ proof, compileCcsteps ctx first rest children = some proof ∧
      Level1.level.Accepts ctx proof (rest.getLast?.getD first).originalGoal := by
  obtain ⟨proof, candidate, accepted⟩ :=
    candidate_ccsteps_from_head_guard guard arity firstFacts restFacts checked
  have ⟨check, claim⟩ := Level1.accepts_iff.mp accepted
  refine ⟨proof, ?_, accepted⟩
  have childCheck : Appeal.checkForest ctx (ccstepsAppeal first rest children).children = true := checked
  simp [compileCcsteps, RuleAppeal.lower, childCheck, candidate, check,
    show proof.claim = (ccstepsAppeal first rest children).conclusion from claim]

theorem candidate_ccsteps_of_guard {ctx : Context} {first : CcStep} {rest : List CcStep}
    {children : List Appeal}
    (guard : (ccstepsAppeal first rest children).sourceGuard ctx = true)
    (arity : TraceArities ctx) (facts : ∀ step ∈ first :: rest, step.rewriteFacts ctx)
    (checked : Appeal.checkForest ctx children = true) :
    ∃ proof, (ccstepsAppeal first rest children).candidate ctx = some proof ∧
      Level1.level.Accepts ctx proof (rest.getLast?.getD first).originalGoal := by
  have firstFacts : headFacts ctx first := by
    have given := facts first (List.mem_cons_self)
    cases evidence : first.evidence with
    | rewrite trace => simpa only [headFacts, evidence] using given
    | contradiction trace => simp only [CcStep.rewriteFacts, evidence] at given
  exact candidate_ccsteps_from_head_guard guard arity firstFacts
    (fun step member => facts step (List.mem_cons_of_mem _ member)) checked

theorem candidate_ccsteps_of_contradiction_head {ctx : Context} {term : Term} {box : Hypbox}
    {trace : EqTrace.Tree} {rest : List CcStep} {children : List Appeal}
    (guard : (ccstepsAppeal ⟨term, box, .contradiction trace⟩ rest children).sourceGuard ctx = true)
    (arity : TraceArities ctx) (facts : CcStepContradictionFacts ctx box trace)
    (restFacts : ∀ step ∈ rest, step.rewriteFacts ctx)
    (checked : Appeal.checkForest ctx children = true) :
    ∃ proof, (ccstepsAppeal ⟨term, box, .contradiction trace⟩ rest children).candidate ctx = some proof ∧
      Level1.level.Accepts ctx proof
        (rest.getLast?.getD ⟨term, box, .contradiction trace⟩).originalGoal :=
  candidate_ccsteps_from_head_guard guard arity facts restFacts checked

theorem compile_ccsteps_of_guard {ctx : Context} {first : CcStep} {rest : List CcStep}
    {children : List Appeal}
    (guard : (ccstepsAppeal first rest children).sourceGuard ctx = true)
    (arity : TraceArities ctx) (facts : ∀ step ∈ first :: rest, step.rewriteFacts ctx)
    (checked : Appeal.checkForest ctx children = true) :
    ∃ proof, compileCcsteps ctx first rest children = some proof ∧
      Level1.level.Accepts ctx proof (rest.getLast?.getD first).originalGoal := by
  have firstFacts : headFacts ctx first := by
    have given := facts first (List.mem_cons_self)
    cases evidence : first.evidence with
    | rewrite trace => simpa only [headFacts, evidence] using given
    | contradiction trace => simp only [CcStep.rewriteFacts, evidence] at given
  exact compile_ccsteps_from_head_guard guard arity firstFacts
    (fun step member => facts step (List.mem_cons_of_mem _ member)) checked

theorem compile_ccsteps_of_contradiction_head {ctx : Context} {term : Term} {box : Hypbox}
    {trace : EqTrace.Tree} {rest : List CcStep} {children : List Appeal}
    (guard : (ccstepsAppeal ⟨term, box, .contradiction trace⟩ rest children).sourceGuard ctx = true)
    (arity : TraceArities ctx) (facts : CcStepContradictionFacts ctx box trace)
    (restFacts : ∀ step ∈ rest, step.rewriteFacts ctx)
    (checked : Appeal.checkForest ctx children = true) :
    ∃ proof, compileCcsteps ctx ⟨term, box, .contradiction trace⟩ rest children = some proof ∧
      Level1.level.Accepts ctx proof
        (rest.getLast?.getD ⟨term, box, .contradiction trace⟩).originalGoal :=
  compile_ccsteps_from_head_guard guard arity facts restFacts checked

end Silmaril.Milawa.Level8.Proofs
