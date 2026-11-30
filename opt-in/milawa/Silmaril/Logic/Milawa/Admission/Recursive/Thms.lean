module

public import Silmaril.Logic.Milawa.Admission.Recursive.Defs
import Silmaril.Proofs.Logic.Milawa.Admission.Recursive.Eval
import Silmaril.Proofs.Logic.Milawa.Admission.Recursive.Soundness
import Silmaril.Proofs.Logic.Milawa.Admission.Extension
import Silmaril.Proofs.Logic.Milawa.Admission

public section

namespace Silmaril.Milawa.Admission.Recursive

theorem compile_checked {event : DefineEvent} {body : Body} (compiled : compile event = .ok body) :
    profile event body = true :=
  Proofs.compile_checked compiled

/-- An interpretation of the new symbol can be replaced in the conditional evaluator
by a callback that agrees at the actual values of all demands in that interpretation. -/
theorem eval_only_demands (body : Body) {name : String} (valid : body.valid name = true)
    (prior interpret : Interpretation) (env : Valuation) (g : List Object → Object)
    (base : prior.BaseCompatible)
    (keep : ∀ target, target ≠ name → ∀ values, interpret target values = prior target values)
    (agree : ∀ c ∈ body.demanded name interpret env,
      interpret name (c.actuals.map (Term.eval interpret env)) = g (c.actuals.map (Term.eval interpret env))) :
    body.eval prior env (interpret name) = body.eval prior env g :=
  Proofs.eval_congr base keep body valid agree

/-- Applying the source substitution to a lambda's call-map entry preserves the ordered
actual and ruler values obtained in its bound local valuation. -/
theorem eval_substituted_call (prior : Interpretation) (env : Valuation)
    (formals : List String) (actuals : Arguments) (call : RecursiveCall)
    (length : formals.length = actuals.length) (closed : callClosedOver formals call = true) :
    let localEnv := bindValues formals (Term.evalArgs prior env actuals)
    let substituted := call.substitute (formals.zip actuals.toList)
    substituted.actuals.map (Term.eval prior env) = call.actuals.map (Term.eval prior localEnv) ∧
      substituted.rulers.map (Term.eval prior env) = call.rulers.map (Term.eval prior localEnv) :=
  Proofs.eval_substituted_call prior env formals actuals call length closed

/-- The live entries retain their order, including those substituted through lambdas. -/
theorem demands_in_source_order (prior : Interpretation) (env : Valuation)
    {event : DefineEvent} {body : Body} (checked : profile event body = true) :
    (body.demanded event.name prior env).Sublist (callMap event.name event.body) :=
  Proofs.demands_in_source_order prior env checked

/-- The admitted recursion-free measure has the same value after assigning the new signature. -/
theorem measure_unchanged {event : DefineEvent} {body : Body}
    (checked : profile event body = true) (prior : Interpretation) (run : List Object → Object)
    (input : List Object) :
    measureAt event (event.assign run prior) input = measureAt event prior input :=
  Proofs.measure_assigned checked prior run input

/-- A measure closed over an aligned prefix of formals ignores the remaining values.
For example, the measure on X in LOGIC.FLAG-TERM-VARS ignores its accumulator. -/
theorem measure_ignores_suffix (event : DefineEvent) (prior : Interpretation)
    (prefixFormals suffixFormals : List String) (values suffixValues : List Object)
    (formals : event.formals = prefixFormals ++ suffixFormals)
    (length : prefixFormals.length = values.length)
    (closed : closedOver prefixFormals event.measure = true) :
    measureAt event prior (values ++ suffixValues) =
      event.measure.eval prior (bindValues prefixFormals values) :=
  Proofs.measure_ignores_suffix event prior prefixFormals suffixFormals values suffixValues
    formals length closed

/-- Each dynamic demand is in the original source call map. All its branch rulers are
non-NIL and its exact admitted progress formula forces the interpreted ordinal decrease. -/
theorem demand_decreases {event : DefineEvent} {state next : State} {prior : Interpretation}
    {body : Body} (model : state.ValidModel prior) (checked : profile event body = true)
    (notPresent : notEquation ∈ state.context.axioms) (accepted : event.admit state = .ok next)
    (input : List Object) (call : RecursiveCall)
    (demanded : call ∈ body.demanded event.name prior (bindValues event.formals input)) :
    call ∈ callMap event.name event.body ∧
      (∀ ruler ∈ call.rulers, ruler.eval prior (bindValues event.formals input) ≠ .nil) ∧
      decreases event prior (call.actuals.map (Term.eval prior (bindValues event.formals input))) input :=
  Proofs.demand_progress model checked notPresent accepted input call demanded

/-- Pull back the well-founded order on recognized values along the admitted measure. -/
theorem admitted_wellFounded {event : DefineEvent} {state next : State} {prior : Interpretation}
    {body : Body} (model : state.ValidModel prior) (checked : profile event body = true)
    (accepted : event.admit state = .ok next) : WellFounded (decreases event prior) :=
  Proofs.admitted_wf model checked accepted

/-- The checked recursive evaluator realizes the source equation over the independent
term semantics and preserves the admitted world, including primitive and ordinal assignments. -/
theorem admit_valid {event : DefineEvent} {state next : State} {prior : Interpretation}
    {body : Body} (model : state.ValidModel prior) (fresh : event.freshSignature state = true)
    (checked : profile event body = true) (notPresent : notEquation ∈ state.context.axioms)
    (accepted : event.admit state = .ok next) (wf : WellFounded (decreases event prior)) :
    let updated := event.assign (run event prior body wf) prior
    next.context.arities = (event.name, event.formals.length) :: state.context.arities ∧
      event.Realizes updated ∧ event.equation.Valid updated ∧ next.ValidModel updated :=
  let realized := Proofs.realizes model fresh checked notPresent accepted wf
  let ⟨arities, valid⟩ := Admission.Proofs.assignment_sound model fresh realized accepted
  ⟨arities, realized, Admission.Proofs.define_admit_equation_valid realized accepted, valid⟩

end Silmaril.Milawa.Admission.Recursive
