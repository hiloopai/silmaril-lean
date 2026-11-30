module

public import Silmaril.Logic.Milawa.Admission.Recursive.Defs
import Silmaril.Logic.Milawa.Admission.Thms
import Silmaril.Proofs.Logic.Milawa.Admission
import Silmaril.Proofs.Logic.Milawa.Admission.Extension
import Silmaril.Proofs.Logic.Milawa.Admission.Recursive.Eval
import Silmaril.Proofs.Logic.Milawa.Soundness

public section

namespace Silmaril.Milawa.Admission.Recursive.Proofs

variable {event : DefineEvent} {state next : State} {prior : Interpretation} {body : Body}

theorem compile_checked (compiled : compile event = .ok body) : profile event body = true := by
  unfold compile at compiled
  split at compiled
  · contradiction
  · cases h : compileBody event.name event.body with
    | error => simp [h, Bind.bind, Except.bind] at compiled
    | ok candidate =>
      simp only [h, Bind.bind, Except.bind] at compiled
      split at compiled
      · cases compiled
        assumption
      · contradiction

theorem measure_absent (checked : profile event body = true) :
    event.measure.mentions event.name = false := by
  simp only [profile, Bool.and_eq_true] at checked
  simpa using checked.1.1.1.1.1

theorem measure_ignores_suffix (event : DefineEvent) (prior : Interpretation)
    (prefixFormals suffixFormals : List String) (values suffixValues : List Object)
    (formals : event.formals = prefixFormals ++ suffixFormals)
    (length : prefixFormals.length = values.length)
    (closed : closedOver prefixFormals event.measure = true) :
    measureAt event prior (values ++ suffixValues) =
      event.measure.eval prior (bindValues prefixFormals values) := by
  rw [measureAt, formals]
  apply Silmaril.Milawa.Proofs.eval_agree
  intro name free
  have member : name ∈ prefixFormals := by
    simpa using List.all_eq_true.mp closed name free
  have someValue := Silmaril.Milawa.Proofs.lookup_zip_isSome (args := values) (Nat.le_of_eq length) member
  simp only [bindValues, List.zip_append length, List.lookup_append]
  cases h : (prefixFormals.zip values).lookup name with
  | none => simp [h] at someValue
  | some _ => rfl

private structure CheckedProfile (event : DefineEvent) (body : Body) : Prop where
  valid : body.valid event.name = true
  termEq : body.term event.name = event.body
  mapEq : body.calls event.name = callMap event.name event.body
  nonempty : body.calls event.name ≠ []
  arity : ∀ c ∈ body.calls event.name, c.actuals.length = event.formals.length

private theorem check_profile (checked : profile event body = true) : CheckedProfile event body := by
  simp only [profile, Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨⟨_, valid⟩, termEq⟩, mapEq⟩, nonempty⟩, arity⟩ := checked
  exact ⟨valid, termEq, mapEq, by simpa using nonempty, fun c mem => by
    simpa using List.all_eq_true.mp arity c mem⟩

theorem demands_in_source_order (prior : Interpretation) (env : Valuation)
    (checked : profile event body = true) :
    (body.demanded event.name prior env).Sublist (callMap event.name event.body) :=
  (check_profile checked).mapEq ▸ demands_sublist body event.name prior env

private theorem obligation_member (checked : CheckedProfile event body) :
    event.ordinalObligation ∈ event.obligations ∧
      ∀ c ∈ body.calls event.name, event.progressObligation c ∈ event.obligations := by
  have eq : event.obligations = event.ordinalObligation :: (body.calls event.name).map event.progressObligation := by
    unfold DefineEvent.obligations
    rw [← checked.mapEq]
    cases h : body.calls event.name with
    | nil => exact False.elim (checked.nonempty h)
    | cons _ _ => rfl
  rw [eq]
  exact ⟨List.mem_cons_self, fun c mem => List.mem_cons_of_mem _ (List.mem_map_of_mem mem)⟩

private theorem obligations (model : state.ValidModel prior) (accepted : event.admit state = .ok next) :
    ∀ f ∈ event.obligations, f.Valid prior :=
  event.obligations_valid model.1 (fun _ => model.2.1) (fun _ => model.2.2) accepted

theorem admitted_wf (model : state.ValidModel prior) (checked : profile event body = true)
    (accepted : event.admit state = .ok next) : WellFounded (decreases event prior) := by
  have member := (obligation_member (check_profile checked)).1
  have recognizes := obligations model accepted event.ordinalObligation member
  let value (input : List Object) : prior.OrdinalValues :=
    ⟨measureAt event prior input, recognizes (bindValues event.formals input)⟩
  exact InvImage.wf value model.2.2.wellFounded

private theorem progress (model : state.ValidModel prior) (checked : CheckedProfile event body)
    (accepted : event.admit state = .ok next) (input : List Object)
    (call : RecursiveCall) (member : call ∈ body.calls event.name)
    (live : ∀ ruler ∈ call.rulers, ruler.eval prior (bindValues event.formals input) ≠ .nil) :
    decreases event prior (call.actuals.map (Term.eval prior (bindValues event.formals input))) input := by
  let env := bindValues event.formals input
  have proof := obligations model accepted _ ((obligation_member checked).2 call member) env
  unfold DefineEvent.progressObligation at proof
  rcases (Silmaril.Milawa.Proofs.holds_disjoin prior env _ _).mp proof with exactDecrease | deadRuler
  · have closed := Admission.Proofs.define_admit_measure_closed accepted
    have bound : ∀ n ∈ event.measure.freeVars, n ∈ event.formals := by
      intro n mem
      simpa using List.all_eq_true.mp closed n mem
    change prior "ORD<" [(event.measure.substitute (event.formals.zip call.actuals)).eval prior env,
      event.measure.eval prior env] = .symbol "T" at exactDecrease
    rwa [Silmaril.Milawa.Proofs.eval_substitute_zip prior env event.formals call.actuals
      event.measure bound (checked.arity call member).symm] at exactDecrease
  · obtain ⟨f, inList, held⟩ := deadRuler
    obtain ⟨ruler, inRulers, rfl⟩ := List.mem_map.mp inList
    exact False.elim (live ruler inRulers held)

theorem demand_progress (model : state.ValidModel prior) (checked : profile event body = true)
    (notPresent : notEquation ∈ state.context.axioms) (accepted : event.admit state = .ok next)
    (input : List Object) (call : RecursiveCall)
    (demanded : call ∈ body.demanded event.name prior (bindValues event.formals input)) :
    call ∈ callMap event.name event.body ∧
      (∀ ruler ∈ call.rulers, ruler.eval prior (bindValues event.formals input) ≠ .nil) ∧
      decreases event prior (call.actuals.map (Term.eval prior (bindValues event.formals input))) input := by
  have profile' := check_profile checked
  have law := notExact model.2.1 (model.1.1 _ notPresent)
  have member := (demands_sublist body event.name prior _).mem demanded
  have live := demanded_rulers law body profile'.valid call demanded
  exact ⟨profile'.mapEq ▸ member, live, progress model profile' accepted input call member live⟩

theorem measure_assigned (checked : profile event body = true) (prior : Interpretation)
    (run : List Object → Object) (input : List Object) :
    measureAt event (event.assign run prior) input = measureAt event prior input :=
  Admission.Proofs.eval_agrees
    (fun target different args => Admission.Proofs.assign_agrees event run prior target args
      (.inl different)) _ _ (measure_absent checked)

theorem realizes (model : state.ValidModel prior) (fresh : event.freshSignature state = true)
    (checked : profile event body = true)
    (notPresent : notEquation ∈ state.context.axioms) (accepted : event.admit state = .ok next)
    (wf : WellFounded (decreases event prior)) :
    event.Realizes (event.assign (run event prior body wf) prior) := by
  have profile' := check_profile checked
  let after := event.assign (run event prior body wf) prior
  have keep (target : String) (different : target ≠ event.name) (args : List Object) :
      after target args = prior target args :=
    Admission.Proofs.assign_agrees event _ prior target args (.inl different)
  intro input arity
  let env := bindValues event.formals input
  change after event.name input = event.body.eval after env
  have self (values : List Object) (len : values.length = event.formals.length) :
      after event.name values = run event prior body wf values := by
    simp [after, DefineEvent.assign, assignSignature, len]
  let bounded := fun child =>
    if decreases event prior child input then run event prior body wf child else .nil
  let approx := event.assign bounded prior
  have approxModel : state.ValidModel approx :=
    Admission.Proofs.reassignment_model bounded model fresh
  have keepApprox (target : String) (different : target ≠ event.name) (args : List Object) :
      approx target args = prior target args :=
    Admission.Proofs.assign_agrees event _ prior target args (.inl different)
  rw [self input arity, ← profile'.termEq, ← eval_term model.2.1 keep body profile'.valid]
  rw [run.eq_def]
  change body.eval prior env (approx event.name) = body.eval prior env (after event.name)
  apply eval_congr model.2.1 keepApprox body profile'.valid
  intro call demanded
  obtain ⟨member, _, smaller⟩ := demand_progress approxModel checked notPresent accepted input call demanded
  rw [← profile'.mapEq] at member
  let values := call.actuals.map (Term.eval approx env)
  have len : values.length = event.formals.length := by
    simpa only [List.length_map, values] using profile'.arity call member
  have smallerInPrior : decreases event prior values input := by
    change approx "ORD<" [measureAt event approx values, measureAt event approx input] =
      .symbol "T" at smaller
    rw [measure_assigned checked prior bounded values, measure_assigned checked prior bounded input,
      approxModel.2.2.2, ← model.2.2.2] at smaller
    exact smaller
  change approx event.name values = after event.name values
  rw [self values len]
  simp [approx, DefineEvent.assign, assignSignature, len, bounded, smallerInPrior]

end Silmaril.Milawa.Admission.Recursive.Proofs
