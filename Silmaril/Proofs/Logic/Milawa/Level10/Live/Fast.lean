module

public import Silmaril.Logic.Milawa.Level10.Live.Fast.Defs
import Silmaril.Logic.Milawa.Level10.Live.Thms
import Silmaril.Logic.Milawa.ClauseRewrite.Thms
import Silmaril.Logic.Milawa.Level8.Thms
import Silmaril.Logic.Milawa.Level8.Inference.Thms

public section

namespace Silmaril.Milawa.Level10.Live.Fast.Proofs

open ClauseRewrite.Live (Control)
open Level8 (CcStep)
open OrderedRewrite (Batch)

private def AccMatches (fallback done : List Term) : List CcStep → Prop
  | [] => fallback = done
  | first :: _ => first.residualGoal.isNone = false ∧ Typed.prime first = done

private theorem sweepAcc (ctrl : Control) (todo done fallback : List Term) (acc : List CcStep)
    (aligned : AccMatches fallback done acc) :
    Fast.sweep ctrl todo done (acc.flatMap CcStep.forcedGoals) =
      (Live.sweep ctrl todo done acc).map (Summary.ofSteps fallback) := by
  induction todo generalizing done acc with
  | nil =>
    cases acc with
    | nil => simp [Fast.sweep, Live.sweep, Summary.ofSteps, (show fallback = done from aligned)]
    | cons first rest =>
      obtain ⟨openHead, prime⟩ := aligned
      simp [Fast.sweep, Live.sweep, Summary.ofSteps, openHead, prime]
  | cons term todo ih =>
    cases selected : takeEvidence ctrl term ⟨todo, done⟩ with
    | none => simp [Fast.sweep, Live.sweep, selected]
    | some evidence =>
      cases evidence with
      | contradiction trace =>
        simp [Fast.sweep, Live.sweep, selected, Summary.ofSteps, CcStep.forcedGoals,
          CcStep.residualGoal, Typed.prime]
      | rewrite trace =>
        by_cases closes : Level8.obvious trace.header.rhs = true
        · simp [Fast.sweep, Live.sweep, selected, closes, Summary.ofSteps, CcStep.forcedGoals,
            CcStep.residualGoal, Typed.prime]
        · have staysOpen : AccMatches fallback (trace.header.rhs :: done)
              (⟨term, ⟨todo, done⟩, .rewrite trace⟩ :: acc) := by
            simp [AccMatches, CcStep.residualGoal, Typed.prime, closes]
          simpa [Fast.sweep, Live.sweep, selected, closes, CcStep.forcedGoals] using
            ih (trace.header.rhs :: done) _ staysOpen

theorem sweepProjection (ctrl : Control) (todo done : List Term) :
    Fast.sweep ctrl todo done [] =
      (Live.sweep ctrl todo done []).map (Summary.ofSteps done) :=
  sweepAcc ctrl todo done done [] rfl

theorem fromCompute {ctx : Context} {worlds : List World} {index : Nat} {plan : Plan}
    {batch : Batch} (computed : compute ctx worlds index plan = some batch) :
    ∃ world, World.resolve ctx index worlds = some world ∧
      Fast.sweep (Control.fromWorld ctx world plan.fields.theoryName) plan.fields.original [] [] =
        some (Summary.ofSteps [] (batch.first :: batch.rest)) := by
  obtain ⟨world, resolved, _, swept, _⟩ := compute_spec computed
  exact ⟨world, resolved, by rw [sweepProjection, swept]; rfl⟩

private theorem sweepSchedule (ctrl : Control) (todo done : List Term) (acc full : List CcStep)
    (computed : Live.sweep ctrl todo done acc = some full) :
    ∃ fresh, full = fresh ++ acc ∧ Typed.sweepOk todo done fresh.reverse = true := by
  induction todo generalizing done acc full with
  | nil =>
    exact ⟨[], (Option.some.inj computed).symm, rfl⟩
  | cons term todo ih =>
    cases selected : takeEvidence ctrl term ⟨todo, done⟩ with
    | none => simp [Live.sweep, selected] at computed
    | some evidence =>
      cases evidence with
      | contradiction trace =>
        have result : ⟨term, ⟨todo, done⟩, .contradiction trace⟩ :: acc = full := by
          simpa [Live.sweep, selected] using computed
        exact ⟨[⟨term, ⟨todo, done⟩, .contradiction trace⟩], result.symm,
          by simp [Typed.sweepOk, CcStep.residualGoal]⟩
      | rewrite trace =>
        let step : CcStep := ⟨term, ⟨todo, done⟩, .rewrite trace⟩
        by_cases closes : Level8.obvious trace.header.rhs = true
        · have result : step :: acc = full := by
            simpa [Live.sweep, selected, closes, step] using computed
          exact ⟨[step], result.symm, by simp [Typed.sweepOk, CcStep.residualGoal, step, closes]⟩
        · have next : Live.sweep ctrl todo (trace.header.rhs :: done) (step :: acc) = some full := by
            simpa [Live.sweep, selected, closes, step] using computed
          obtain ⟨fresh, result, ready⟩ := ih _ _ _ next
          exact ⟨fresh ++ [step], by simpa only [List.append_assoc, List.singleton_append] using result,
            by simp [Typed.sweepOk, CcStep.residualGoal, step, closes, ready]⟩

theorem scheduleOfCompute {ctx : Context} {worlds : List World} {index : Nat} {plan : Plan}
    {batch : Batch} (computed : compute ctx worlds index plan = some batch) :
    Typed.sweepOk plan.fields.original [] (batch.first :: batch.rest).reverse = true := by
  obtain ⟨world, _, _, swept, _⟩ := compute_spec computed
  obtain ⟨fresh, result, ready⟩ := sweepSchedule (Control.fromWorld ctx world plan.fields.theoryName)
    plan.fields.original [] [] _ swept
  simpa only [result, List.append_nil] using ready

private theorem originalAtState (term : Term) (todo done : List Term)
    (evidence : Level8.StepEvidence) :
    ClauseRewrite.stateGoal (term :: todo) done =
      some (CcStep.mk term ⟨todo, done⟩ evidence).originalGoal := by
  cases h : Level8.clause done <;>
    simp [ClauseRewrite.stateGoal, ClauseRewrite.originalGoal, ClauseRewrite.appendDisjunct,
      CcStep.originalGoal, show ClauseRewrite.clause done = Level8.clause done from rfl, h] <;> rfl

private theorem residualAtState (term : Term) (todo done : List Term) (trace : Level8.Trace)
    (opens : ¬ Level8.obvious trace.header.rhs = true) :
    (CcStep.mk term ⟨todo, done⟩ (.rewrite trace)).residualGoal =
      ClauseRewrite.stateGoal todo (trace.header.rhs :: done) := by
  rw [ClauseRewrite.stateGoal_next]
  cases h : Level8.clause todo <;>
    simp [CcStep.residualGoal, opens, Level8.under, ClauseRewrite.resultGoal,
      ClauseRewrite.prependDisjunct, show ClauseRewrite.clause todo = Level8.clause todo from rfl, h] <;> rfl

private def AccReady (todo done : List Term) : List CcStep → Prop
  | [] => True
  | first :: rest =>
    Level8.CompatibleFrom first.originalGoal rest ∧
      first.residualGoal = ClauseRewrite.stateGoal todo done ∧ Typed.prime first = done

private def ResultReady : List CcStep → Prop
  | [] => True
  | first :: rest =>
    Level8.CompatibleFrom first.originalGoal rest ∧ Level8.clause (Typed.prime first) = first.residualGoal

private theorem sweepReady (ctrl : Control) (todo done : List Term) (acc full : List CcStep)
    (prior : AccReady todo done acc) (computed : Live.sweep ctrl todo done acc = some full) :
    ResultReady full := by
  induction todo generalizing done acc full with
  | nil =>
    cases (Option.some.inj computed)
    cases acc with
    | nil => trivial
    | cons first rest =>
      obtain ⟨chain, residual, prime⟩ := prior
      exact ⟨chain, prime.symm ▸ residual.symm⟩
  | cons term todo ih =>
    have connects (evidence : Level8.StepEvidence) :
        Level8.CompatibleFrom (CcStep.mk term ⟨todo, done⟩ evidence).originalGoal acc := by
      cases acc with
      | nil => exact .nil _
      | cons first rest =>
        exact .cons (prior.2.1.trans (originalAtState term todo done evidence)) prior.1
    cases selected : takeEvidence ctrl term ⟨todo, done⟩ with
    | none => simp [Live.sweep, selected] at computed
    | some evidence =>
      cases evidence with
      | contradiction trace =>
        have result : ⟨term, ⟨todo, done⟩, .contradiction trace⟩ :: acc = full := by
          simpa [Live.sweep, selected] using computed
        subst full
        exact ⟨connects _, rfl⟩
      | rewrite trace =>
        let step : CcStep := ⟨term, ⟨todo, done⟩, .rewrite trace⟩
        by_cases closes : Level8.obvious trace.header.rhs = true
        · have result : step :: acc = full := by
            simpa [Live.sweep, selected, closes, step] using computed
          subst full
          exact ⟨connects _, by simp [Level8.clause, step, Typed.prime, CcStep.residualGoal, closes]⟩
        · have next : Live.sweep ctrl todo (trace.header.rhs :: done) (step :: acc) = some full := by
            simpa [Live.sweep, selected, closes, step] using computed
          exact ih (trace.header.rhs :: done) (step :: acc) full
            ⟨connects _, residualAtState term todo done trace closes,
            by simp [Typed.prime, CcStep.residualGoal, step, closes]⟩ next

private theorem rootOfSchedule (original : List Term) (batch : Batch)
    (scheduled : Typed.sweepOk original [] (batch.first :: batch.rest).reverse = true) :
    Level8.clause original = some batch.goal := by
  cases forward : (batch.first :: batch.rest).reverse with
  | nil => simp at forward
  | cons step rest =>
    have last : (batch.first :: batch.rest).getLast? = some step := by
      simp only [List.getLast?_eq_head?_reverse, forward, List.head?_cons]
    rw [List.getLast?_cons, Option.some.injEq] at last
    change _ = some (batch.rest.getLast?.getD batch.first).originalGoal
    rw [last]
    cases original with
    | nil => simp [forward, Typed.sweepOk] at scheduled
    | cons term todo =>
      simp only [forward, Typed.sweepOk, Bool.and_eq_true, beq_iff_eq] at scheduled
      obtain ⟨⟨⟨termEq, leftEq⟩, rightEq⟩, _⟩ := scheduled
      rw [← termEq, ← leftEq]
      simp [Level8.clause, CcStep.originalGoal, rightEq]

private theorem disjoinSyntax (head : Formula) (tail : List Formula)
    (headOk : head.syntaxOk = true) (tailOk : tail.all Formula.syntaxOk = true) :
    (Level1.disjoin head tail).syntaxOk = true := by
  induction tail generalizing head with
  | nil => exact headOk
  | cons next tail ih =>
    obtain ⟨nextOk, restOk⟩ := Bool.and_eq_true_iff.mp tailOk
    exact Bool.and_eq_true_iff.mpr ⟨headOk, ih next nextOk restOk⟩

private theorem formulaSyntaxOfCompute {ctx : Context} {worlds : List World} {index : Nat}
    {plan : Plan} {batch : Batch} (computed : compute ctx worlds index plan = some batch)
    (root : Level8.clause plan.fields.original = some batch.goal) : batch.goal.syntaxOk = true := by
  have checked : plan.fields.original.all (Level8.termAtbl ctx) = true := by
    by_cases valid : plan.fields.original.all (Level8.termAtbl ctx) = true
    · exact valid
    · cases world : World.resolve ctx index worlds <;> simp [compute, world, valid] at computed
  cases original : plan.fields.original with
  | nil => simp [original, Level8.clause] at root
  | cons term todo =>
    rw [original] at checked root
    obtain ⟨termOk, todoOk⟩ := Bool.and_eq_true_iff.mp checked
    have literalOk (term : Term) (ok : Level8.termAtbl ctx term = true) :
        (Level8.literal term).syntaxOk = true :=
      Bool.and_eq_true_iff.mpr ⟨Level8.Inference.term_syntax_of_atbl ok, rfl⟩
    have todoSyntax : (todo.map Level8.literal).all Formula.syntaxOk = true := by
      simp only [List.all_eq_true, List.mem_map]
      rintro _ ⟨t, mem, rfl⟩
      exact literalOk t (List.all_eq_true.mp todoOk t mem)
    exact (Option.some.inj root) ▸ disjoinSyntax _ _ (literalOk _ termOk) todoSyntax

theorem structureOfCompute {ctx : Context} {worlds : List World} {index : Nat} {plan : Plan}
    {batch : Batch} (computed : compute ctx worlds index plan = some batch) :
    Typed.sweepOk plan.fields.original [] (batch.first :: batch.rest).reverse = true ∧
      Level8.clause plan.fields.original = some batch.goal ∧
      Level8.clause (Typed.prime batch.first) = batch.premises.residual ∧
      batch.goal.syntaxOk = true ∧
      Level8.compatibleFrom batch.first.originalGoal batch.rest = true := by
  have scheduled := scheduleOfCompute computed
  have root := rootOfSchedule _ _ scheduled
  obtain ⟨world, _, _, swept, _⟩ := compute_spec computed
  obtain ⟨chain, residual⟩ := sweepReady (Control.fromWorld ctx world plan.fields.theoryName)
    plan.fields.original [] [] _ trivial swept
  exact ⟨scheduled, root, residual, formulaSyntaxOfCompute computed root,
    (Level8.compatibleFrom_iff _ _).2 chain⟩

private theorem recordGuardIff {ctx : Context} {worlds : List World} {index : Nat}
    {fields : PlanFields} {batch : Batch} (computed : compute ctx worlds index ⟨fields, none⟩ = some batch)
    (goal : Formula) (claims : List Formula) :
    ((goal == batch.goal) && Typed.recordClaimsGuard ctx fields batch claims) = true ↔
      CompilerChecks ctx batch ∧
      Matches fields (Summary.ofSteps [] (batch.first :: batch.rest)) goal claims := by
  obtain ⟨schedule, orig, residual, goalSyntax, chain⟩ := structureOfCompute computed
  simp only [Typed.recordClaimsGuard, Typed.recordShape, Batch.claimGuard,
    CompilerChecks, List.all_cons, Bool.and_eq_true, beq_iff_eq]
  have forcedEq : Silmaril.Milawa.keepLast (Summary.ofSteps [] (batch.first :: batch.rest)).forced =
      batch.premises.forced := rfl
  have primeEq : (Summary.ofSteps [] (batch.first :: batch.rest)).prime = Typed.prime batch.first := rfl
  constructor
  · rintro ⟨rfl, ⟨⟨⟨⟨_, prime⟩, forced⟩, _⟩, residual'⟩, ⟨⟨⟨⟨_, head⟩, tail⟩, _⟩, ordered⟩⟩
    have children : claims = orderedPremises fields.prime fields.forced := by
      rw [ordered]
      change batch.premises.residual.toList ++ batch.premises.forced =
        (Level8.clause fields.prime).toList ++ fields.forced
      rw [residual', forced]
    exact ⟨⟨head, tail⟩, ⟨prime.trans primeEq.symm, forced.trans forcedEq.symm, orig, children⟩⟩
  · rintro ⟨⟨head, tail⟩, ⟨prime, forced, conclusion, children⟩⟩
    have root := Option.some.inj (conclusion.symm.trans orig)
    have prime' := prime.trans primeEq
    have forced' := forced.trans forcedEq
    have residual' := prime'.symm ▸ residual
    have ordered : claims = batch.premises.ordered := by
      rw [children]
      change (Level8.clause fields.prime).toList ++ fields.forced =
        batch.premises.residual.toList ++ batch.premises.forced
      rw [residual', forced']
    exact ⟨root, ⟨⟨⟨⟨schedule, prime'⟩, forced'⟩, orig⟩, residual'⟩,
      ⟨⟨⟨⟨goalSyntax, head⟩, tail⟩, chain⟩, ordered⟩⟩

theorem computeFastIff (ctx : Context) (worlds : List World) (index : Nat)
    (fields : PlanFields) (batch : Batch) :
    compute ctx worlds index ⟨fields, none⟩ = some batch ↔
      fields.original.all (Level8.termAtbl ctx) = true ∧
      ∃ world, World.resolve ctx index worlds = some world ∧
        Live.sweep (Control.fromWorld ctx world fields.theoryName) fields.original [] [] =
          some (batch.first :: batch.rest) := by
  cases resolved : World.resolve ctx index worlds with
  | none => simp [compute, resolved]
  | some world =>
    cases swept : Live.sweep (Control.fromWorld ctx world fields.theoryName) fields.original [] [] with
    | none => simp [compute, resolved, swept]
    | some steps =>
      cases steps with
      | nil => simp [compute, resolved, swept, Plan.recordMatches, Batch.ofList]
      | cons first rest =>
        cases batch
        simp [compute, resolved, swept, Plan.recordMatches, Batch.ofList]

theorem claimsGuardIff (ctx : Context) (worlds : List World) (index : Nat)
    (fields : PlanFields) (goal : Formula) (claims : List Formula) :
    Live.claimsGuard ctx worlds index ⟨fields, none⟩ goal claims = true ↔
      fields.original.all (Level8.termAtbl ctx) = true ∧
      ∃ world batch summary, World.resolve ctx index worlds = some world ∧
        Live.sweep (Control.fromWorld ctx world fields.theoryName) fields.original [] [] =
          some (batch.first :: batch.rest) ∧ CompilerChecks ctx batch ∧
        Fast.sweep (Control.fromWorld ctx world fields.theoryName) fields.original [] [] = some summary ∧
        Matches fields summary goal claims := by
  constructor
  · intro accepted
    obtain ⟨batch, computed, good, guard⟩ := record_of_guard accepted
    have checked := (recordGuardIff computed goal claims).1
      (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr good, guard⟩)
    obtain ⟨atbl, world, resolved, swept⟩ := (computeFastIff ctx worlds index fields batch).1 computed
    refine ⟨atbl, world, batch, _, resolved, swept, checked.1, ?_, checked.2⟩
    rw [sweepProjection, swept]
    rfl
  · rintro ⟨atbl, world, batch, summary, resolved, swept, checked, fast, expected⟩
    have computed := (computeFastIff ctx worlds index fields batch).2 ⟨atbl, world, resolved, swept⟩
    rw [sweepProjection, swept] at fast
    have projected : Summary.ofSteps [] (batch.first :: batch.rest) = summary := Option.some.inj fast
    simpa only [Live.claimsGuard, computed] using
      (recordGuardIff computed goal claims).2 ⟨checked, projected.symm ▸ expected⟩

end Silmaril.Milawa.Level10.Live.Fast.Proofs
