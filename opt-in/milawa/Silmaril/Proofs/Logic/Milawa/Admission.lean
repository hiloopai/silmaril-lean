module

public import Silmaril.Logic.Milawa.Admission.Defs
public import Silmaril.Logic.Milawa.Staged.Defs
import Silmaril.Proofs.Logic.Milawa.Soundness

public section

namespace Silmaril.Milawa.Admission.Proofs

theorem ordered_witnesses {ctx : Context} (claims : List Formula)
    (proved : ∀ f ∈ claims, BaselineDerivable ctx f) :
    ∃ proofs, proofs.map Appeal.conclusion = claims ∧ Appeal.checkList ctx proofs = true := by
  induction claims with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons head tail ih =>
    obtain ⟨proof, checked, exactClaim⟩ := proved head (by simp)
    obtain ⟨rest, order, checks⟩ := ih (fun f mem => proved f (List.mem_cons_of_mem _ mem))
    exact ⟨proof :: rest, by simp [exactClaim, order],
      by simp [Appeal.checkList_cons, checked, checks]⟩

private theorem eval_formals (interpret : Interpretation) (env : Valuation)
    (formals : List String) :
    Term.evalArgs interpret env (.ofList (formals.map Term.var)) = formals.map env := by
  induction formals <;> simp_all [Arguments.ofList, Term.evalArgs, Term.eval]

private theorem bind_formals (formals : List String) (env : Valuation) {name : String}
    (mem : name ∈ formals) : bindValues formals (formals.map env) name = env name := by
  induction formals with
  | nil => simp at mem
  | cons head tail ih =>
    by_cases same : name = head
    · subst head; simp [bindValues]
    · have inTail := (List.mem_cons.mp mem).resolve_left same
      have differs : (name == head) = false := by simpa using same
      simpa [bindValues, List.lookup, differs] using ih inTail

private theorem eval_bound (interpret : Interpretation) (env : Valuation) (formals : List String)
    (body : Term) (closed : closedOver formals body = true) :
    body.eval interpret (bindValues formals (formals.map env)) = body.eval interpret env := by
  apply Silmaril.Milawa.Proofs.eval_agree
  intro name free
  apply bind_formals
  simpa [closedOver, List.all_eq_true] using (List.all_eq_true.mp closed) name free

theorem equation_valid {event : DefineEvent} {interpret : Interpretation}
    (closed : closedOver event.formals event.body = true) (realized : event.Realizes interpret) :
    event.equation.Valid interpret := by
  intro env
  simp only [DefineEvent.equation, Formula.holds, Term.eval, eval_formals]
  exact (realized _ (List.length_map ..)).trans (eval_bound interpret env _ _ closed)

theorem witnessAxiom_valid {event : SkolemEvent} {interpret : Interpretation}
    (closed : closedOver (event.bound :: event.formals) event.body = true)
    (realized : event.Realizes interpret) : event.witnessAxiom.Valid interpret := by
  intro env
  simp only [SkolemEvent.witnessAxiom, Formula.holds, Term.eval, Term.evalArgs, eval_formals]
  by_cases nil : event.body.eval interpret env = .nil
  · exact Or.inl nil
  · refine Or.inr (realized _ (List.length_map ..) ⟨env event.bound, ?_⟩)
    rw [← List.map_cons, eval_bound interpret env _ _ closed]
    exact nil

private theorem insert_valid {interpret : Interpretation} {f : Formula} {fs : List Formula}
    (valid : f.Valid interpret) (prior : ∀ p ∈ fs, p.Valid interpret) :
    ∀ p ∈ insertFormula f fs, p.Valid interpret := by
  unfold insertFormula
  split
  · exact prior
  · intro p mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact valid
    · exact prior p mem

private theorem prepare_preserves {state next : State} {name : String} {formals : List String}
    {key : DefinitionKey} (checked : state.prepare name formals key = .ok next) :
    next.context.axioms = state.context.axioms ∧ next.context.theorems = state.context.theorems ∧
      next.context.baseEval = state.context.baseEval ∧ next.context.induction = state.context.induction := by
  simp only [State.prepare] at checked
  split at checked <;> try contradiction
  split at checked <;> try contradiction
  split at checked <;> try contradiction
  split at checked <;> try contradiction
  cases checked
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem define_checked {state next : State} {event : DefineEvent}
    {conclusions : List Formula} {checker : Context → Bool}
    (checked : event.checkWith state conclusions checker = .ok next) :
    state.prepare event.name event.formals (.function event.formals event.rawBody) = .ok next ∧
      closedOver event.formals event.body = true ∧ closedOver event.formals event.measure = true ∧
      conclusions = event.obligations ∧ checker next.context = true := by
  unfold DefineEvent.checkWith at checked
  cases body : translateTerm event.rawBody with
  | error => simp [body, Bind.bind, Except.bind] at checked
  | ok translated =>
    cases prep : state.prepare event.name event.formals (.function event.formals event.rawBody) with
    | error =>
      by_cases same : translated = event.body <;>
        simp [body, prep, same, Bind.bind, Except.bind, throw] at checked
    | ok ready =>
      simp only [body, Bind.bind, Except.bind] at checked
      split at checked
      · contradiction
      · simp only [prep] at checked
        split at checked
        · contradiction
        · rename_i closed
          split at checked
          · contradiction
          · split at checked
            · contradiction
            · rename_i conclusions
              split at checked
              · contradiction
              · rename_i proofs
                cases checked
                simp_all

theorem define_admitWith_obligations {state next : State} {event : DefineEvent}
    {conclusions : List Formula} {checker : Context → Bool}
    (accepted : event.admitWith state conclusions checker = .ok next) :
    ∃ ready, state.prepare event.name event.formals (.function event.formals event.rawBody) = .ok ready ∧
      conclusions = event.obligations ∧ checker ready.context = true := by
  unfold DefineEvent.admitWith at accepted
  cases checked : event.checkWith state conclusions checker with
  | error => simp [checked, Bind.bind, Except.bind] at accepted
  | ok ready =>
    obtain ⟨prepared, _, _, order, proofs⟩ := define_checked checked
    exact ⟨ready, prepared, order, proofs⟩

theorem define_admit_obligations {state next : State} {event : DefineEvent}
    {checker : Context → List Appeal → Bool}
    (accepted : event.admit state checker = .ok next) :
    ∃ ready, state.prepare event.name event.formals (.function event.formals event.rawBody) = .ok ready ∧
      event.appeals.map Appeal.conclusion = event.obligations ∧
      checker ready.context event.appeals = true := by
  unfold DefineEvent.admit at accepted
  cases checked : event.check state checker with
  | error => simp [checked, Bind.bind, Except.bind] at accepted
  | ok ready =>
    obtain ⟨prepared, _, _, order, proofs⟩ := define_checked checked
    exact ⟨ready, prepared, order, proofs⟩

theorem define_admitWith_witness {state next : State} {event : DefineEvent}
    {conclusions : List Formula} {checker : Context → Bool}
    (accepted : event.admitWith state conclusions checker = .ok next)
    (witnesses : ∀ ctx, checker ctx = true →
      ∃ proofs, proofs.map Appeal.conclusion = conclusions ∧ Appeal.checkList ctx proofs = true) :
    ∃ proofs, { event with appeals := proofs }.admit state = .ok next := by
  unfold DefineEvent.admitWith at accepted
  cases checked : event.checkWith state conclusions checker with
  | error => simp [checked, Bind.bind, Except.bind] at accepted
  | ok ready =>
    obtain ⟨prep, _, _, _, passed⟩ := define_checked checked
    obtain ⟨proofs, order, verified⟩ := witnesses ready.context passed
    let witnessed := { event with appeals := proofs }
    have obligations : { event with appeals := proofs }.obligations = event.obligations := by
      cases event
      rfl
    have equation : witnessed.equation = event.equation := by
      cases event
      rfl
    have same : witnessed.check state = event.checkWith state conclusions checker := by
      simp only [DefineEvent.check, DefineEvent.checkWith, witnessed, order, obligations, prep,
        Bind.bind, Except.bind, passed, verified]
    refine ⟨proofs, ?_⟩
    change witnessed.admit state = .ok next
    simpa only [DefineEvent.admit, same, checked, equation] using accepted

private theorem skolem_checked {state next : State} {event : SkolemEvent}
    (checked : event.check state = .ok next) :
    state.prepare event.name event.formals (.function event.formals event.runtimeBody) = .ok next ∧
      closedOver (event.bound :: event.formals) event.body = true ∧
      event.body.wellFormed (arity state.context) = true := by
  unfold SkolemEvent.check at checked
  cases body : translateTerm event.rawBody with
  | error => simp [body, Bind.bind, Except.bind] at checked
  | ok translated =>
    simp only [body, Bind.bind, Except.bind] at checked
    split at checked
    · contradiction
    · split at checked
      · contradiction
      · split at checked
        · contradiction
        · rename_i closed
          split at checked
          · contradiction
          · rename_i formed
            exact ⟨checked, by simpa using closed, by simpa using formed⟩

theorem define_obligations_valid {event : DefineEvent} {state next : State}
    {interpret : Interpretation}
    (prior : state.context.Valid interpret)
    (base : state.context.baseEval = true → interpret.BaseCompatible)
    (ordinal : state.context.induction = true → WellFounded interpret.ordinalLt)
    (accepted : event.admit state = .ok next) :
    ∀ f ∈ event.obligations, f.Valid interpret := by
  unfold DefineEvent.admit at accepted
  cases checked : event.check state with
  | error => simp [checked, Bind.bind, Except.bind] at accepted
  | ok ready =>
    obtain ⟨prep, _, _, conclusions, proofs⟩ := define_checked checked
    obtain ⟨axioms, thms, baseEval, induction⟩ := prepare_preserves prep
    rw [← conclusions]
    apply Silmaril.Milawa.Proofs.checkList_sound (ctx := ready.context)
      (by simpa only [Context.Valid, axioms, thms] using prior)
      (by simpa only [baseEval] using base) (by simpa only [induction] using ordinal) _ proofs

theorem define_admit_valid {event : DefineEvent} {state next : State} {interpret : Interpretation}
    (prior : state.context.Valid interpret) (realized : event.Realizes interpret)
    (accepted : event.admit state = .ok next) : next.context.Valid interpret := by
  unfold DefineEvent.admit at accepted
  cases checked : event.check state with
  | error => simp [checked, Bind.bind, Except.bind] at accepted
  | ok ready =>
    simp only [checked, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at accepted
    obtain ⟨prep, closed, _, _, _⟩ := define_checked checked
    have thms := (prepare_preserves prep).2.1
    subst next
    exact ⟨insert_valid (equation_valid closed realized) prior.1, thms ▸ prior.2⟩

theorem define_admit_measure_closed {event : DefineEvent} {state next : State}
    (accepted : event.admit state = .ok next) : closedOver event.formals event.measure = true := by
  unfold DefineEvent.admit at accepted
  cases checked : event.check state with
  | error => simp [checked, Bind.bind, Except.bind] at accepted
  | ok _ => exact (define_checked checked).2.2.1

theorem define_admit_equation_valid {event : DefineEvent} {state next : State}
    {interpret : Interpretation} (realized : event.Realizes interpret)
    (accepted : event.admit state = .ok next) : event.equation.Valid interpret := by
  unfold DefineEvent.admit at accepted
  cases checked : event.check state with
  | error => simp [checked, Bind.bind, Except.bind] at accepted
  | ok _ => exact equation_valid (define_checked checked).2.1 realized

private theorem prepare_fresh_arities {state ready : State} {name : String} {formals : List String}
    {key : DefinitionKey} (fresh : state.context.arities.lookup name = none)
    (prep : state.prepare name formals key = .ok ready) :
    ready.context.arities = (name, formals.length) :: state.context.arities := by
  simp only [State.prepare] at prep
  split at prep <;> try contradiction
  split at prep <;> try contradiction
  split at prep <;> try contradiction
  simp [fresh] at prep
  subst ready
  rfl

theorem define_admit_fresh_arities {event : DefineEvent} {state next : State}
    (fresh : state.context.arities.lookup event.name = none)
    (accepted : event.admit state = .ok next) :
    next.context.arities = (event.name, event.formals.length) :: state.context.arities := by
  unfold DefineEvent.admit at accepted
  cases checked : event.check state with
  | error => simp [checked, Bind.bind, Except.bind] at accepted
  | ok ready =>
    simp only [checked, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at accepted
    have arities := prepare_fresh_arities fresh (define_checked checked).1
    subst next
    exact arities

theorem skolem_admit_shape {event : SkolemEvent} {state next : State}
    (fresh : state.context.arities.lookup event.name = none)
    (accepted : event.admit state = .ok next) :
    next.context.arities = (event.name, event.formals.length) :: state.context.arities ∧
      next.context.axioms = insertFormula event.witnessAxiom state.context.axioms ∧
      next.context.theorems = state.context.theorems ∧
      closedOver (event.bound :: event.formals) event.body = true ∧
      event.body.wellFormed (arity state.context) = true := by
  unfold SkolemEvent.admit at accepted
  cases checked : event.check state with
  | error => simp [checked, Bind.bind, Except.bind] at accepted
  | ok ready =>
    simp only [checked, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at accepted
    obtain ⟨prep, closed, formed⟩ := skolem_checked checked
    have arities := prepare_fresh_arities fresh prep
    subst next
    exact ⟨arities, rfl, (prepare_preserves prep).2.1, closed, formed⟩

theorem define_admit_duplicate {event : DefineEvent} {state next : State}
    {interpret : Interpretation} (prior : state.context.Valid interpret)
    (present : event.equation ∈ state.context.axioms) (accepted : event.admit state = .ok next) :
    next.context.Valid interpret := by
  unfold DefineEvent.admit at accepted
  cases checked : event.check state with
  | error => simp [checked, Bind.bind, Except.bind] at accepted
  | ok ready =>
    simp only [checked, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at accepted
    have thms := (prepare_preserves (define_checked checked).1).2.1
    subst next
    simpa [Context.Valid, insertFormula, present, thms] using prior

theorem skolem_admit_valid {event : SkolemEvent} {state next : State} {interpret : Interpretation}
    (prior : state.context.Valid interpret) (realized : event.Realizes interpret)
    (accepted : event.admit state = .ok next) : next.context.Valid interpret := by
  unfold SkolemEvent.admit at accepted
  cases checked : event.check state with
  | error => simp [checked, Bind.bind, Except.bind] at accepted
  | ok ready =>
    simp only [checked, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at accepted
    obtain ⟨prep, closed, _⟩ := skolem_checked checked
    have thms := (prepare_preserves prep).2.1
    subst next
    exact ⟨insert_valid (witnessAxiom_valid closed realized) prior.1, thms ▸ prior.2⟩

theorem event_admit_valid {event : Event} {state next : State} {interpret : Interpretation}
    (prior : state.context.Valid interpret)
    (base : state.context.baseEval = true → interpret.BaseCompatible)
    (ordinal : state.context.induction = true → WellFounded interpret.ordinalLt)
    (realized : event.Realizes interpret)
    (accepted : event.admit state = .ok next) : next.context.Valid interpret := by
  cases event with
  | define event => exact define_admit_valid prior realized accepted
  | skolem event => exact skolem_admit_valid prior realized accepted
  | verify event =>
    simp only [Event.admit, Event.admitWith] at accepted
    split at accepted
    · contradiction
    · rename_i verified
      have validity := Silmaril.Milawa.Proofs.verify_sound prior base ordinal verified
      have same : _ := verified
      unfold VerifyEvent.apply VerifyEvent.applyWith at same
      split at same
      · cases same; cases accepted
        exact ⟨prior.1, insert_valid validity.1 prior.2⟩
      · contradiction

end Silmaril.Milawa.Admission.Proofs
