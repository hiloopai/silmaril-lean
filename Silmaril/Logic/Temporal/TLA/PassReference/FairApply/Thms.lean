module

public import Silmaril.Logic.Temporal.TLA.PassReference.FairApply.Defs
public import Silmaril.Logic.Temporal.TLA.PassReference.FairClauses.Thms
public import Silmaril.Logic.Temporal.TLA.PassReference.FairCall.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.PassReference.FairApply
import Silmaril.Proofs.Logic.Temporal.TLA.PassReference.FairApply.Unary
import Silmaril.Logic.Temporal.TLA.Thms

/-! # A certified compiled fairness formula with first-order calls is the reference formula

For every resolved input, compiled form and interpretation, on the infix chain
`Safe /\ F₁ /\ … /\ Fₖ` and the bulleted list `/\ Safe /\ F₁ … /\ Fₖ`, where
each `Fᵢ` is a `WF` or `SF` clause of a named action or of a call
`A(t₁, …, tₙ)` of a first-order definition with state-level actuals:

* The argument vector: `bindParameters_lookup` (simultaneous substitution:
  parameter `j` of the call environment is bound to the `j`-th actual, and
  `bindParameters_lookup_other`: nothing else is bound) and
  `Input.denoteArguments_eq_some` (one meaning per actual, each denoted at its
  own site with no binder in scope).
* The call scope: `CallScope.checkCall_denote`, `CallScope.denoteCall_eq_some`,
  `CallScope.denoteCallWith_eq_some` and `CallScope.denoteCall_state` hold in
  any `CallScope`; the clause theorems below are their instances.
* The call: `FairApplyInput.lowerCall_denote` and `checkAction_denote` (a
  checked call evaluates to its reference meaning, through
  `Input.lower_denote` with the parameters bound in the binder environment);
  `denoteCall_eq_some` and `denoteCallWith_eq_some` (capture-free
  instantiation: the call means the callee's body with the parameters bound to
  the actuals' call-site meanings, all at once); `denoteCall_congr`;
  `Input.denote_state` and `denoteCall_state` (state-level actuals are state
  functions); `denoteCall_fairEnabled`.
* The formula: `certifies_toFormula`, `CertifiedFairApply.toFormula_eq` and
  `sat_iff`, and their bulleted counterparts.
* The shared walks: `certifiesClause_toFormula` (a checked clause is its
  reference clause) and `certifiesItems_toFormula` (checked list items are the
  conjunction of their clauses), for bases other than a named `Safe`.
* The unary API: `FairApplyInput.ofRegistry_of_unary` (every input the unary
  reader accepts is read here as an agreeing input),
  `FairCallsInput.AgreesApply.certifies` and `.denoteParts` (the unary check
  implies this check, with the same reference meanings),
  `CertifiedFairCalls.toApply` and `CertifiedFairCalls.denoteFairApply_eq`.

The parser, the resolver, the level check, the compiled lowering and any
exporter are not proved here. -/

public section

namespace Silmaril.Logic.Temporal.TLA.PassReference

open Resolution DataElab

universe u v


variable {V : Type u} {signature : ExternalSignature} (I : DataElab.Temporal.Interpretation V signature)
  (rigid : BindingId → V)

/-! ## The argument vector -/

theorem parameterId_inj {home : Site} {i j : Nat} : parameterId home i = parameterId home j ↔ i = j :=
  Proofs.Logic.Temporal.TLA.PassReference.FairApply.parameterId_inj

theorem bindParameters_length {α : Type v} (home : Site) (start : Nat) (values : List α) :
    (bindParameters home start values).length = values.length :=
  Proofs.Logic.Temporal.TLA.PassReference.FairApply.bindParameters_length home start values

/-- Simultaneous substitution: in the environment of a call, parameter
`start + i` is bound to the `i`-th value. -/
theorem bindParameters_lookup {α : Type v} (home : Site) (start : Nat) (values : List α) (i : Nat) :
    (bindParameters home start values).lookup (parameterId home (start + i)) = values[i]? :=
  Proofs.Logic.Temporal.TLA.PassReference.FairApply.bindParameters_lookup home start values i

/-- A declaration that is not a parameter of the callee is not bound by the
call: the call environment captures no other name. -/
theorem bindParameters_lookup_other {α : Type v} (home : Site) {id : BindingId}
    (other : ∀ i, id ≠ parameterId home i) (start : Nat) (values : List α) :
    (bindParameters home start values).lookup id = none :=
  Proofs.Logic.Temporal.TLA.PassReference.FairApply.bindParameters_lookup_other home other start values

/-- The actuals' meanings: one per actual, in order, each denoted at its own
site with no binder in scope. -/
theorem Input.denoteArguments_eq_some {ops : DataOperations V} {B : Booleans V} (input : Input)
    {arguments : List (Site × Shape)} {values : List (Meaning V)} :
    input.denoteArguments ops B rigid arguments = some values ↔
      arguments.length = values.length ∧
        ∀ entry ∈ arguments.zip values, input.denote ops B rigid [] entry.1.1 entry.1.2 = some entry.2 :=
  Proofs.Logic.Temporal.TLA.PassReference.FairApply.denoteArguments_eq_some rigid input

/-- A state-level shape denotes a state function when every binder in scope does. -/
theorem Input.denote_state {ops : DataOperations V} {B : Booleans V} (input : Input) (shape : Shape)
    {env : List (BindingId × Meaning V)} {site : Site} {meaning : Meaning V} (state : shape.isState = true)
    (scope : ∀ entry ∈ env, ∀ current next next', entry.2 current next = entry.2 current next')
    (h : input.denote ops B rigid env site shape = some meaning) :
    ∀ current next next', meaning current next = meaning current next' :=
  Proofs.Logic.Temporal.TLA.PassReference.FairApply.denote_state rigid input shape state scope h

/-! ## The call -/

/-- A checked call, in any call scope, evaluates to the reference meaning of
the call. `FairApplyInput.checkAction_denote` and the direct calls of
`SpecApply` both use it. -/
theorem CallScope.checkCall_denote (scope : CallScope) {callee : BindingId} {arguments : List (Site × Shape)}
    {p : DataElab.Temporal.Predicate signature} (h : scope.checkCall callee arguments p = true) :
    ∃ meaning, scope.denoteCall I.data I.booleans rigid callee arguments = some meaning ∧
      PredicateEvaluates I rigid p meaning :=
  Proofs.Logic.Temporal.TLA.PassReference.FairApply.checkCall_denote I rigid scope h

/-- The call-scope form of `FairApplyInput.denoteCall_eq_some`. -/
theorem CallScope.denoteCall_eq_some {ops : DataOperations V} {B : Booleans V} {scope : CallScope}
    {callee : BindingId} {arguments : List (Site × Shape)} {meaning : Meaning V} :
    scope.denoteCall ops B rigid callee arguments = some meaning ↔
      arguments.all (·.2.isState) = true ∧ ∃ values, scope.caller.denoteArguments ops B rigid arguments = some values ∧
        scope.denoteCallWith ops B rigid callee values = some meaning :=
  Proofs.Logic.Temporal.TLA.PassReference.FairApply.scope_denoteCall_eq_some rigid

/-- The call-scope form of `FairApplyInput.denoteCallWith_eq_some`. -/
theorem CallScope.denoteCallWith_eq_some {ops : DataOperations V} {B : Booleans V} {scope : CallScope}
    {callee : BindingId} {values : List (Meaning V)} {meaning : Meaning V} :
    scope.denoteCallWith ops B rigid callee values = some meaning ↔
      ∃ body shape, scope.callee callee = some (body, values.length) ∧ Shape.ofSurface body.body = some shape ∧
        body.denote ops B rigid (bindParameters body.home 0 values) (body.home.child .body) shape = some meaning :=
  Proofs.Logic.Temporal.TLA.PassReference.FairApply.scope_denoteCallWith_eq_some rigid

/-- The call-scope form of `FairApplyInput.denoteCall_state`. -/
theorem CallScope.denoteCall_state {ops : DataOperations V} {B : Booleans V} {scope : CallScope}
    {callee : BindingId} {arguments : List (Site × Shape)} {meaning : Meaning V}
    (h : scope.denoteCall ops B rigid callee arguments = some meaning) :
    ∃ functions : List ((BindingId → V) → V),
      scope.caller.denoteArguments ops B rigid arguments = some (functions.map fun f current _ => f current) ∧
      scope.denoteCallWith ops B rigid callee (functions.map fun f current _ => f current) = some meaning :=
  Proofs.Logic.Temporal.TLA.PassReference.FairApply.scope_denoteCall_state rigid h

theorem FairApplyInput.lowerCall_denote {input : FairApplyInput} {callee : BindingId}
    {arguments : List (Site × Shape)} {term : Term signature} (h : input.lowerCall callee arguments = some term) :
    ∃ meaning, input.denoteCall I.data I.booleans rigid callee arguments = some meaning ∧
      Evaluates I.data I.booleans I.external rigid term meaning :=
  Proofs.Logic.Temporal.TLA.PassReference.FairApply.lowerCall_denote I rigid h

theorem FairApplyInput.checkAction_denote (input : FairApplyInput) (action : FairApplyAction)
    {p : DataElab.Temporal.Predicate signature} (h : input.checkAction action p = true) :
    ∃ meaning, input.denoteAction I.data I.booleans rigid action = some meaning ∧
      PredicateEvaluates I rigid p meaning :=
  Proofs.Logic.Temporal.TLA.PassReference.FairApply.checkAction_denote I rigid input action h

/-- Capture-free instantiation: the call's meaning is `denoteCallWith`, which
reads only the callee, at the actuals' meanings, each denoted at its call-site
position with no binder in scope. -/
theorem FairApplyInput.denoteCall_eq_some {ops : DataOperations V} {B : Booleans V} {input : FairApplyInput}
    {callee : BindingId} {arguments : List (Site × Shape)} {meaning : Meaning V} :
    input.denoteCall ops B rigid callee arguments = some meaning ↔
      arguments.all (·.2.isState) = true ∧ ∃ values, input.spec.denoteArguments ops B rigid arguments = some values ∧
        input.denoteCallWith ops B rigid callee values = some meaning :=
  Proofs.Logic.Temporal.TLA.PassReference.FairApply.denoteCall_eq_some rigid

/-- Simultaneous instantiation: with exactly one meaning per parameter, the
callee's body is denoted once, with every parameter bound to its actual
(`bindParameters_lookup`). -/
theorem FairApplyInput.denoteCallWith_eq_some {ops : DataOperations V} {B : Booleans V}
    {input : FairApplyInput} {callee : BindingId} {values : List (Meaning V)} {meaning : Meaning V} :
    input.denoteCallWith ops B rigid callee values = some meaning ↔
      ∃ body shape, input.callee callee = some (body, values.length) ∧ Shape.ofSurface body.body = some shape ∧
        body.denote ops B rigid (bindParameters body.home 0 values) (body.home.child .body) shape = some meaning :=
  Proofs.Logic.Temporal.TLA.PassReference.FairApply.denoteCallWith_eq_some rigid

/-- Two calls of the same callee whose actuals mean the same mean the same. -/
theorem FairApplyInput.denoteCall_congr {ops : DataOperations V} {B : Booleans V}
    {input input' : FairApplyInput} {callee : BindingId} {arguments arguments' : List (Site × Shape)}
    {meaning : Meaning V}
    (callees : input.denoteCallWith ops B rigid callee = input'.denoteCallWith ops B rigid callee)
    (admitted : arguments'.all (·.2.isState) = true)
    (same : input.spec.denoteArguments ops B rigid arguments = input'.spec.denoteArguments ops B rigid arguments')
    (h : input.denoteCall ops B rigid callee arguments = some meaning) :
    input'.denoteCall ops B rigid callee arguments' = some meaning := by
  obtain ⟨-, values, hv, hc⟩ := (FairApplyInput.denoteCall_eq_some rigid).mp h
  exact (FairApplyInput.denoteCall_eq_some rigid).mpr ⟨admitted, values, same ▸ hv, callees ▸ hc⟩

/-- State-level actuals are state functions: the call means the callee's body
with each parameter bound to the current value of its actual, and the
parameter's prime to its next value. -/
theorem FairApplyInput.denoteCall_state {ops : DataOperations V} {B : Booleans V} {input : FairApplyInput}
    {callee : BindingId} {arguments : List (Site × Shape)} {meaning : Meaning V}
    (h : input.denoteCall ops B rigid callee arguments = some meaning) :
    ∃ functions : List ((BindingId → V) → V),
      input.spec.denoteArguments ops B rigid arguments = some (functions.map fun f current _ => f current) ∧
      input.denoteCallWith ops B rigid callee (functions.map fun f current _ => f current) = some meaning :=
  Proofs.Logic.Temporal.TLA.PassReference.FairApply.denoteCall_state rigid h

/-- Nonstuttering enabledness of a call clause: some successor is a step of
the callee instantiated at the actuals' state functions that changes the
subscript. -/
theorem FairApplyInput.denoteCall_fairEnabled {ops : DataOperations V} {B : Booleans V}
    {input : FairApplyInput} {callee : BindingId} {arguments : List (Site × Shape)} {meaning : Meaning V}
    (h : input.denoteCall ops B rigid callee arguments = some meaning) :
    ∃ functions : List ((BindingId → V) → V),
      input.spec.denoteArguments ops B rigid arguments = some (functions.map fun f current _ => f current) ∧
      ∃ body, input.denoteCallWith ops B rigid callee (functions.map fun f current _ => f current) = some body ∧
        ∀ observation s, fairEnabled B meaning observation s ↔
          ∃ t, B.holds (body s t) ∧ subscriptValue observation t ≠ subscriptValue observation s := by
  obtain ⟨functions, hv, hc⟩ := FairApplyInput.denoteCall_state rigid h
  exact ⟨functions, hv, meaning, hc, fun _ _ => Iff.rfl⟩

/-! ## One clause, and the bulleted items

The clause checker and the item walk shared by the infix and bulleted forms,
exposed for other bases than a named `Safe` (`SpecCallFairInput`). -/

/-- A checked clause is the Core clause of its reference meaning. -/
theorem FairApplyInput.certifiesClause_toFormula {input : FairApplyInput} {clause : FairApplyClause}
    {kind : Surface.Fairness} {p : DataElab.Temporal.Predicate signature}
    {observation : DataElab.Temporal.Observation signature}
    (certified : input.certifiesClause clause kind p observation = true) :
    ∃ meaning : FairMeaning V,
      input.denoteClauses I.data I.booleans rigid [clause] = some [meaning] ∧
      (DataElab.Temporal.Form.fairness kind p observation).toFormula I rigid = meaning.formula I.booleans :=
  Proofs.Logic.Temporal.TLA.PassReference.FairApply.certifiesClause_toFormula I rigid certified

/-- Checked items are the right-nested conjunction of their clauses' Core
formulas, ending in `TRUE`. -/
theorem FairApplyInput.certifiesItems_toFormula (input : FairApplyInput) (clauses : List FairApplyClause)
    (items : List (DataElab.Temporal.Form signature)) (certified : input.certifiesItems clauses items = true) :
    ∃ meanings, input.denoteClauses I.data I.booleans rigid clauses = some meanings ∧
      DataElab.Temporal.Form.junctionFormulaIn .conjunction items I rigid
          (fun _ => (Operations.base (fragment := .core) I.data).enum []) id =
        meanings.foldr (fun clause rest => .conj (clause.formula I.booleans) rest) (.state fun _ => True) :=
  Proofs.Logic.Temporal.TLA.PassReference.FairApply.certifiesItems_toFormula I rigid input clauses items certified

/-! ## The infix chain -/

theorem FairApplyInput.certifies_toFormula {input : FairApplyInput} {form : DataElab.Temporal.Form signature}
    (certified : input.certifies form = true) :
    ∃ init next observation clauses,
      input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      form.toFormula I rigid = fairClausesSpec I.booleans init next observation clauses :=
  Proofs.Logic.Temporal.TLA.PassReference.FairApply.certifies_toFormula I rigid certified

theorem CertifiedFairApply.toFormula_eq {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairApply registry signature id) :
    ∃ init next observation clauses,
      certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      denoteFairApply I.data I.booleans rigid registry id =
        some (fairClausesSpec I.booleans init next observation clauses) ∧
      certified.formula.toFormula I rigid = fairClausesSpec I.booleans init next observation clauses :=
  Proofs.Logic.Temporal.TLA.PassReference.FairApply.toFormula_eq I rigid certified

theorem CertifiedFairApply.sat_iff {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairApply registry signature id) (σ : Behavior (BindingId → V)) :
    ∃ init next observation clauses,
      certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      ((certified.formula.toFormula I rigid).Sat σ ↔
        (safety I.booleans init next observation).Sat σ ∧
          ∀ clause ∈ clauses,
            (fairPremise clause.kind fun j => fairEnabled I.booleans clause.action clause.observation (σ j)) →
              ∀ i, ∃ j, i ≤ j ∧ fairStep I.booleans clause.action clause.observation (σ j) (σ (j + 1))) :=
  Proofs.Logic.Temporal.TLA.PassReference.FairApply.sat_iff I rigid certified σ

theorem CertifiedFairApply.sat_stutterInvariant {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairApply registry signature id) :
    StutterInvariant (certified.formula.toFormula I rigid).Sat :=
  Formula.sat_stutterInvariant _

theorem lowerFairApplyCertified_fst (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (maxDepth : Nat) (id : BindingId) :
    (lowerFairApplyCertified registry externalLevels signature maxDepth id).map Prod.fst =
      DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id := by
  unfold lowerFairApplyCertified
  cases DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id <;> rfl

/-! ## The bulleted list -/

theorem FairApplyInput.certifiesBullets_toFormula {input : FairApplyInput}
    {form : DataElab.Temporal.Form signature} (certified : input.certifiesBullets form = true) :
    ∃ init next observation clauses,
      input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      form.toFormula I rigid = fairBulletsSpec I.booleans init next observation clauses :=
  Proofs.Logic.Temporal.TLA.PassReference.FairApply.certifiesBullets_toFormula I rigid certified

theorem CertifiedFairApplyBullets.toFormula_eq {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairApplyBullets registry signature id) :
    ∃ init next observation clauses,
      certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      denoteFairApplyBullets I.data I.booleans rigid registry id =
        some (fairBulletsSpec I.booleans init next observation clauses) ∧
      certified.formula.toFormula I rigid = fairBulletsSpec I.booleans init next observation clauses :=
  Proofs.Logic.Temporal.TLA.PassReference.FairApply.bullets_toFormula_eq I rigid certified

theorem CertifiedFairApplyBullets.sat_iff {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairApplyBullets registry signature id) (σ : Behavior (BindingId → V)) :
    ∃ init next observation clauses,
      certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation, clauses) ∧
      ((certified.formula.toFormula I rigid).Sat σ ↔
        (safety I.booleans init next observation).Sat σ ∧
          ∀ clause ∈ clauses,
            (fairPremise clause.kind fun j => fairEnabled I.booleans clause.action clause.observation (σ j)) →
              ∀ i, ∃ j, i ≤ j ∧ fairStep I.booleans clause.action clause.observation (σ j) (σ (j + 1))) :=
  Proofs.Logic.Temporal.TLA.PassReference.FairApply.bullets_sat_iff I rigid certified σ

theorem CertifiedFairApplyBullets.sat_stutterInvariant {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairApplyBullets registry signature id) :
    StutterInvariant (certified.formula.toFormula I rigid).Sat :=
  Formula.sat_stutterInvariant _

theorem lowerFairApplyBulletsCertified_fst (registry : CheckedRegistry)
    (externalLevels : Levels.ExternalLevels) (maxDepth : Nat) (id : BindingId) :
    (lowerFairApplyBulletsCertified registry externalLevels signature maxDepth id).map Prod.fst =
      DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id := by
  unfold lowerFairApplyBulletsCertified
  cases DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id <;> rfl

/-! ## The unary API -/

/-- Every input the unary infix reader accepts is read by this module's reader,
from the same registry and definition, as an agreeing input. -/
theorem FairApplyInput.ofRegistry_of_unary {registry : CheckedRegistry} {id : BindingId}
    {input : FairCallsInput} (h : FairCallsInput.ofRegistry registry id = some input) :
    ∃ apply, FairApplyInput.ofRegistry registry id = some apply ∧ input.AgreesApply apply :=
  Proofs.Logic.Temporal.TLA.PassReference.FairApply.Unary.ofRegistry_apply h

/-- The bulleted counterpart of `ofRegistry_of_unary`. -/
theorem FairApplyInput.ofRegistryBullets_of_unary {registry : CheckedRegistry} {id : BindingId}
    {input : FairCallsInput} (h : FairCallsInput.ofRegistryBullets registry id = some input) :
    ∃ apply, FairApplyInput.ofRegistryBullets registry id = some apply ∧ input.AgreesApply apply :=
  Proofs.Logic.Temporal.TLA.PassReference.FairApply.Unary.ofRegistryBullets_apply h

/-- The unary infix check implies this module's check of the same form. -/
theorem FairCallsInput.AgreesApply.certifies {input : FairCallsInput} {apply : FairApplyInput}
    (agree : input.AgreesApply apply) {form : DataElab.Temporal.Form signature}
    (h : input.certifies form = true) : apply.certifies form = true :=
  Proofs.Logic.Temporal.TLA.PassReference.FairApply.Unary.certifies_apply agree h

/-- The unary bulleted check implies this module's bulleted check of the same form. -/
theorem FairCallsInput.AgreesApply.certifiesBullets {input : FairCallsInput} {apply : FairApplyInput}
    (agree : input.AgreesApply apply) {form : DataElab.Temporal.Form signature}
    (h : input.certifiesBullets form = true) : apply.certifiesBullets form = true :=
  Proofs.Logic.Temporal.TLA.PassReference.FairApply.Unary.certifiesBullets_apply agree h

/-- A unary call means what its one-argument call means here. -/
theorem FairCallsInput.AgreesApply.denoteCall {ops : DataOperations V} {B : Booleans V}
    {input : FairCallsInput} {apply : FairApplyInput} (agree : input.AgreesApply apply) {callee : BindingId}
    {argument : Site} {actual : Shape} {meaning : Meaning V}
    (h : input.denoteCall ops B rigid callee argument actual = some meaning) :
    apply.denoteCall ops B rigid callee [(argument, actual)] = some meaning :=
  Proofs.Logic.Temporal.TLA.PassReference.FairApply.Unary.denoteCall_apply agree h

/-- The reference meanings of the parts agree. -/
theorem FairCallsInput.AgreesApply.denoteParts {ops : DataOperations V} {B : Booleans V}
    {input : FairCallsInput} {apply : FairApplyInput} (agree : input.AgreesApply apply)
    {parts : Meaning V × Meaning V × List (Meaning V) × List (FairMeaning V)}
    (h : input.denoteParts ops B rigid = some parts) : apply.denoteParts ops B rigid = some parts :=
  Proofs.Logic.Temporal.TLA.PassReference.FairApply.Unary.denoteParts_apply agree h

/-- A unary infix certificate, as a certificate of this module for the same
compiled formula. -/
def CertifiedFairCalls.toApply {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairCalls registry signature id) : CertifiedFairApply registry signature id :=
  match selected : FairApplyInput.ofRegistry registry id with
  | some apply => ⟨certified.formula, apply, selected, by
      obtain ⟨apply', selected', agree⟩ := FairApplyInput.ofRegistry_of_unary certified.selected
      rw [selected] at selected'
      cases selected'
      exact agree.certifies certified.certified⟩
  | none => False.elim (by
      obtain ⟨_, selected', _⟩ := FairApplyInput.ofRegistry_of_unary certified.selected
      rw [selected] at selected'
      cases selected')

/-- A unary bulleted certificate, as a bulleted certificate of this module. -/
def CertifiedFairCallBullets.toApply {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairCallBullets registry signature id) : CertifiedFairApplyBullets registry signature id :=
  match selected : FairApplyInput.ofRegistryBullets registry id with
  | some apply => ⟨certified.formula, apply, selected, by
      obtain ⟨apply', selected', agree⟩ := FairApplyInput.ofRegistryBullets_of_unary certified.selected
      rw [selected] at selected'
      cases selected'
      exact agree.certifiesBullets certified.certified⟩
  | none => False.elim (by
      obtain ⟨_, selected', _⟩ := FairApplyInput.ofRegistryBullets_of_unary certified.selected
      rw [selected] at selected'
      cases selected')

theorem CertifiedFairCalls.toApply_formula {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairCalls registry signature id) : certified.toApply.formula = certified.formula := by
  unfold CertifiedFairCalls.toApply
  split
  · rfl
  · exact False.elim (by
      obtain ⟨_, selected', _⟩ := FairApplyInput.ofRegistry_of_unary certified.selected
      simp_all)

theorem CertifiedFairCallBullets.toApply_formula {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairCallBullets registry signature id) :
    certified.toApply.formula = certified.formula := by
  unfold CertifiedFairCallBullets.toApply
  split
  · rfl
  · exact False.elim (by
      obtain ⟨_, selected', _⟩ := FairApplyInput.ofRegistryBullets_of_unary certified.selected
      simp_all)

/-- Where the unary path certifies a definition, this module's reference
formula of that definition is the unary reference formula. -/
theorem CertifiedFairCalls.denoteFairApply_eq {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairCalls registry signature id) :
    denoteFairApply I.data I.booleans rigid registry id = denoteFairCalls I.data I.booleans rigid registry id := by
  obtain ⟨init, next, observation, clauses, parts, unary, -⟩ := certified.toFormula_eq I rigid
  obtain ⟨apply, selected, agree⟩ := FairApplyInput.ofRegistry_of_unary certified.selected
  rw [unary]
  simp [denoteFairApply, selected, FairApplyInput.denote, agree.denoteParts rigid parts]

/-- The bulleted counterpart of `CertifiedFairCalls.denoteFairApply_eq`. -/
theorem CertifiedFairCallBullets.denoteFairApplyBullets_eq {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFairCallBullets registry signature id) :
    denoteFairApplyBullets I.data I.booleans rigid registry id =
      denoteFairCallBullets I.data I.booleans rigid registry id := by
  obtain ⟨init, next, observation, clauses, parts, unary, -⟩ := certified.toFormula_eq I rigid
  obtain ⟨apply, selected, agree⟩ := FairApplyInput.ofRegistryBullets_of_unary certified.selected
  rw [unary]
  simp [denoteFairApplyBullets, selected, FairApplyInput.denoteBullets, agree.denoteParts rigid parts]

end Silmaril.Logic.Temporal.TLA.PassReference
