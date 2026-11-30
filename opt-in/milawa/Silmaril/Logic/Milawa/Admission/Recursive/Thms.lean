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

/-- The conditional evaluator only depends on callback values at the recorded demands,
using exactly the old interpretation's evaluations of their ordered actual arguments. -/
theorem eval_only_demands (body : Body) (prior : Interpretation) (env : Valuation)
    (f g : List Object → Object)
    (agree : ∀ c ∈ body.demanded prior env,
      f (c.actuals.map (Term.eval prior env)) = g (c.actuals.map (Term.eval prior env))) :
    body.eval prior env f = body.eval prior env g :=
  Proofs.eval_congr body agree

/-- The admitted recursion-free measure has the same value after assigning the new signature. -/
theorem measure_unchanged {event : DefineEvent} {body : Body}
    (checked : profile event body = true) (prior : Interpretation) (run : List Object → Object)
    (input : List Object) :
    measureAt event (event.assign run prior) input = measureAt event prior input :=
  Admission.Proofs.eval_agrees
    (fun target different args => Admission.Proofs.assign_agrees event run prior target args
      (.inl different)) _ _ (Proofs.measure_absent checked)

/-- Each dynamic demand is in the original source call map. All its branch rulers are
non-NIL and its exact admitted progress formula forces the interpreted ordinal decrease. -/
theorem demand_decreases {event : DefineEvent} {state next : State} {prior : Interpretation}
    {body : Body} (model : state.ValidModel prior) (checked : profile event body = true)
    (notPresent : notEquation ∈ state.context.axioms) (accepted : event.admit state = .ok next)
    (input : List Object) (call : RecursiveCall)
    (demanded : call ∈ body.demanded prior (bindValues event.formals input)) :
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
  let realized := Proofs.realizes model checked notPresent accepted wf
  let ⟨arities, valid⟩ := Admission.Proofs.assignment_sound model fresh realized accepted
  ⟨arities, realized, Admission.Proofs.define_admit_equation_valid realized accepted, valid⟩

end Silmaril.Milawa.Admission.Recursive
