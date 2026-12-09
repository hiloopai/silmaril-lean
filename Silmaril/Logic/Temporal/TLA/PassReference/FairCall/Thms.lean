module

public import Silmaril.Logic.Temporal.TLA.PassReference.FairCall.Defs
public import Silmaril.Logic.Temporal.TLA.PassReference.FairClauses.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.PassReference.FairCall
import Silmaril.Logic.Temporal.TLA.Thms

/-! # A certified compiled fairness formula with action calls is the reference formula

For every resolved input, compiled form and interpretation, not only for
fixtures, on the infix chain `Safe /\ F₁ /\ … /\ Fₙ` and the bulleted list
`/\ Safe /\ F₁ … /\ Fₙ`, where each `Fᵢ` is a `WF` or `SF` clause of a named
action or of a call `A(t)` of a unary definition with a name or literal actual:

* `FairCallsInput.checkAction_denote`: one checked action, named or called,
  evaluates to its reference meaning (`lowerCall_denote` for a call: the
  actual's term evaluates to the actual's meaning, so `Input.lower_denote`
  applies with the parameter bound in the binder environment).
* `FairCallsInput.certifies_toFormula`, `CertifiedFairCalls.toFormula_eq`: a
  certified infix chain is `fairClausesSpec` of the input's reference meanings.
  `certifiesBullets_toFormula` and `CertifiedFairCallBullets.toFormula_eq`: a
  certified list is `fairBulletsSpec`.
* `CertifiedFairCalls.sat_iff`, `CertifiedFairCallBullets.sat_iff`: the safety
  part and, for every clause, its premise on its own nonstuttering
  `fairEnabled` forcing recurrent `fairStep`s of its own action.
* The call: `FairCallsInput.denoteCall_eq_some` (capture-free instantiation:
  the call's meaning is `denoteCallWith`, a function of the callee alone,
  applied to the actual's meaning, denoted at the call site with no binder in
  scope); `denote_actual_state` and `FairCallsInput.denoteCall_state` (an
  admitted actual is a state function, so the parameter reads the actual's
  current value and its prime the next value); and
  `FairCallsInput.denoteCall_fairEnabled` (the clause's enabledness is
  `ENABLED ⟨A(t)⟩_e` on the callee instantiated at that state function).
* `lowerFairCallsCertified_fst`, `lowerFairCallBulletsCertified_fst`: the
  entry points return exactly the compiled result of `lowerFormula`.

The parser, the resolver, the level check, the compiled lowering and any
exporter are not proved here. The certificate reads their outputs. -/

public section

namespace Silmaril.Logic.Temporal.TLA.PassReference

open Resolution DataElab

universe u

variable {V : Type u} {signature : ExternalSignature} (I : DataElab.Temporal.Interpretation V signature)
  (rigid : BindingId → V)

/-! ## The call -/

theorem FairCallsInput.lowerCall_denote {input : FairCallsInput} {callee : BindingId} {argument : Site}
    {actual : Shape} {term : Term signature} (h : input.lowerCall callee argument actual = some term) :
    ∃ meaning, input.denoteCall I.data I.booleans rigid callee argument actual = some meaning ∧
      Evaluates I.data I.booleans I.external rigid term meaning :=
  Proofs.Logic.Temporal.TLA.PassReference.FairCall.lowerCall_denote I rigid h

theorem FairCallsInput.checkAction_denote (input : FairCallsInput) (action : FairAction)
    {p : DataElab.Temporal.Predicate signature} (h : input.checkAction action p = true) :
    ∃ meaning, input.denoteAction I.data I.booleans rigid action = some meaning ∧
      PredicateEvaluates I rigid p meaning :=
  Proofs.Logic.Temporal.TLA.PassReference.FairCall.checkAction_denote I rigid input action h

/-- Capture-free instantiation: the call's meaning is the callee's meaning
(`denoteCallWith`, which reads only the callee) at the actual's meaning, and
the actual is denoted at its call-site position with no binder in scope. -/
theorem FairCallsInput.denoteCall_eq_some {ops : DataOperations V} {B : Booleans V} {input : FairCallsInput}
    {callee : BindingId} {argument : Site} {actual : Shape} {meaning : Meaning V} :
    input.denoteCall ops B rigid callee argument actual = some meaning ↔
      actual.isActual = true ∧ ∃ value, input.spec.denote ops B rigid [] argument actual = some value ∧
        input.denoteCallWith ops B rigid callee value = some meaning :=
  Proofs.Logic.Temporal.TLA.PassReference.FairCall.denoteCall_eq_some rigid

/-- Two calls of the same callee whose actuals mean the same mean the same. -/
theorem FairCallsInput.denoteCall_congr {ops : DataOperations V} {B : Booleans V} {input input' : FairCallsInput}
    {callee : BindingId} {argument argument' : Site} {actual actual' : Shape} {meaning : Meaning V}
    (callees : input.denoteCallWith ops B rigid callee = input'.denoteCallWith ops B rigid callee)
    (admitted : actual'.isActual = true)
    (same : input.spec.denote ops B rigid [] argument actual = input'.spec.denote ops B rigid [] argument' actual')
    (h : input.denoteCall ops B rigid callee argument actual = some meaning) :
    input'.denoteCall ops B rigid callee argument' actual' = some meaning := by
  obtain ⟨-, value, hv, hc⟩ := (FairCallsInput.denoteCall_eq_some rigid).mp h
  exact (FairCallsInput.denoteCall_eq_some rigid).mpr ⟨admitted, value, same ▸ hv, callees ▸ hc⟩

/-- An admitted actual (a name or a literal, with no binder in scope) is a
state function: its meaning ignores the next state. -/
theorem denote_actual_state {ops : DataOperations V} {B : Booleans V} {input : Input} {site : Site}
    {actual : Shape} {value : Meaning V} (admitted : actual.isActual = true)
    (h : input.denote ops B rigid [] site actual = some value) :
    ∀ current next next', value current next = value current next' :=
  Proofs.Logic.Temporal.TLA.PassReference.FairCall.denote_actual_state rigid admitted h

/-- The call means the callee's body with its parameter bound to the state
function `value` of the actual: the parameter reads `value` at the current
state and its prime at the next state. -/
theorem FairCallsInput.denoteCall_state {ops : DataOperations V} {B : Booleans V} {input : FairCallsInput}
    {callee : BindingId} {argument : Site} {actual : Shape} {meaning : Meaning V}
    (h : input.denoteCall ops B rigid callee argument actual = some meaning) :
    ∃ value : (BindingId → V) → V,
      input.spec.denote ops B rigid [] argument actual = some (fun current _ => value current) ∧
      input.denoteCallWith ops B rigid callee (fun current _ => value current) = some meaning :=
  Proofs.Logic.Temporal.TLA.PassReference.FairCall.denoteCall_state rigid h

/-- Nonstuttering enabledness of a call clause: some successor is a step of
the callee instantiated at the actual's state function that changes the
subscript. A successor that keeps the subscript does not count. -/
theorem FairCallsInput.denoteCall_fairEnabled {ops : DataOperations V} {B : Booleans V} {input : FairCallsInput}
    {callee : BindingId} {argument : Site} {actual : Shape} {meaning : Meaning V}
    (h : input.denoteCall ops B rigid callee argument actual = some meaning) :
    ∃ value : (BindingId → V) → V,
      input.spec.denote ops B rigid [] argument actual = some (fun current _ => value current) ∧
      ∃ body, input.denoteCallWith ops B rigid callee (fun current _ => value current) = some body ∧
        ∀ observation s, fairEnabled B meaning observation s ↔
          ∃ t, B.holds (body s t) ∧ subscriptValue observation t ≠ subscriptValue observation s := by
  obtain ⟨value, hv, hc⟩ := FairCallsInput.denoteCall_state rigid h
  exact ⟨value, hv, meaning, hc, fun _ _ => Iff.rfl⟩

/-! ## The infix chain -/

theorem FairCallsInput.certifies_toFormula {input : FairCallsInput} {form : DataElab.Temporal.Form signature}
    (certified : input.certifies form = true) :
    ∃ init next observation clauses,
      input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      form.toFormula I rigid = fairClausesSpec I.booleans init next observation clauses :=
  Proofs.Logic.Temporal.TLA.PassReference.FairCall.certifies_toFormula I rigid certified

theorem CertifiedFairCalls.toFormula_eq {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairCalls registry signature id) :
    ∃ init next observation clauses,
      certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      denoteFairCalls I.data I.booleans rigid registry id =
        some (fairClausesSpec I.booleans init next observation clauses) ∧
      certified.formula.toFormula I rigid = fairClausesSpec I.booleans init next observation clauses :=
  Proofs.Logic.Temporal.TLA.PassReference.FairCall.toFormula_eq I rigid certified

theorem CertifiedFairCalls.sat_iff {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairCalls registry signature id) (σ : Behavior (BindingId → V)) :
    ∃ init next observation clauses,
      certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      ((certified.formula.toFormula I rigid).Sat σ ↔
        (safety I.booleans init next observation).Sat σ ∧
          ∀ clause ∈ clauses,
            (fairPremise clause.kind fun j => fairEnabled I.booleans clause.action clause.observation (σ j)) →
              ∀ i, ∃ j, i ≤ j ∧ fairStep I.booleans clause.action clause.observation (σ j) (σ (j + 1))) :=
  Proofs.Logic.Temporal.TLA.PassReference.FairCall.sat_iff I rigid certified σ

theorem CertifiedFairCalls.sat_stutterInvariant {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairCalls registry signature id) :
    StutterInvariant (certified.formula.toFormula I rigid).Sat :=
  Formula.sat_stutterInvariant _

theorem lowerFairCallsCertified_fst (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (maxDepth : Nat) (id : BindingId) :
    (lowerFairCallsCertified registry externalLevels signature maxDepth id).map Prod.fst =
      DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id := by
  unfold lowerFairCallsCertified
  cases DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id <;> rfl

/-! ## The bulleted list -/

theorem FairCallsInput.certifiesBullets_toFormula {input : FairCallsInput}
    {form : DataElab.Temporal.Form signature} (certified : input.certifiesBullets form = true) :
    ∃ init next observation clauses,
      input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      form.toFormula I rigid = fairBulletsSpec I.booleans init next observation clauses :=
  Proofs.Logic.Temporal.TLA.PassReference.FairCall.certifiesBullets_toFormula I rigid certified

theorem CertifiedFairCallBullets.toFormula_eq {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairCallBullets registry signature id) :
    ∃ init next observation clauses,
      certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      denoteFairCallBullets I.data I.booleans rigid registry id =
        some (fairBulletsSpec I.booleans init next observation clauses) ∧
      certified.formula.toFormula I rigid = fairBulletsSpec I.booleans init next observation clauses :=
  Proofs.Logic.Temporal.TLA.PassReference.FairCall.bullets_toFormula_eq I rigid certified

theorem CertifiedFairCallBullets.sat_iff {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairCallBullets registry signature id) (σ : Behavior (BindingId → V)) :
    ∃ init next observation clauses,
      certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      ((certified.formula.toFormula I rigid).Sat σ ↔
        (safety I.booleans init next observation).Sat σ ∧
          ∀ clause ∈ clauses,
            (fairPremise clause.kind fun j => fairEnabled I.booleans clause.action clause.observation (σ j)) →
              ∀ i, ∃ j, i ≤ j ∧ fairStep I.booleans clause.action clause.observation (σ j) (σ (j + 1))) :=
  Proofs.Logic.Temporal.TLA.PassReference.FairCall.bullets_sat_iff I rigid certified σ

theorem CertifiedFairCallBullets.sat_stutterInvariant {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairCallBullets registry signature id) :
    StutterInvariant (certified.formula.toFormula I rigid).Sat :=
  Formula.sat_stutterInvariant _

theorem lowerFairCallBulletsCertified_fst (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (maxDepth : Nat) (id : BindingId) :
    (lowerFairCallBulletsCertified registry externalLevels signature maxDepth id).map Prod.fst =
      DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id := by
  unfold lowerFairCallBulletsCertified
  cases DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id <;> rfl

end Silmaril.Logic.Temporal.TLA.PassReference
