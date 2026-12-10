module

public import Silmaril.Logic.Temporal.TLA.PassReference.FairCall.Defs

/-!
# Pass to reference for fairness of first-order action calls with several arguments

This generalizes the unary call certificate of `PassReference.FairCall` to a
call `A(t₁, …, tₙ)` of a definition with `n ≥ 1` expression parameters:

```
Fair == Safe /\ F₁ /\ … /\ Fₖ            or the bulleted   /\ Safe /\ F₁ … /\ Fₖ
```

where each `Fᵢ` is `WF_e(A)` or `SF_e(A)` of a named action, checked exactly as
in `FairClauses`, or `WF_e(A(t₁, …, tₙ))` or `SF_e(A(t₁, …, tₙ))` with:

* `A` a definition of the selected module whose binding has `n ≥ 1` slots,
  all of them expression slots (no operator parameters, so no higher-order
  calls), and whose body is in the action fragment of `Input.lower`: it calls
  no other definition, so it is not recursive;
* exactly `n` arguments, each written as an expression;
* each actual `tⱼ` a *state-level* shape of the fragment (`Shape.isState`): a
  name, a literal, `\lnot`, `=`, `/=`, the Boolean connectives and nullary
  `LET`, with no prime anywhere. Each actual is lowered and denoted at its own
  site `.argument j` of the call, in the caller's scope (no binder).

**The compiled call.** `DataElab.Temporal.lowerFormula` lowers `A(t₁, …, tₙ)`
as one data term: it checks the number of arguments against the binding's
slots, lowers each actual at `.argument j`, then lowers the callee body at its
home with the formals `home.child (.parameter j)` bound to the actuals'
terms, all at once (`DataElab`'s `applyClosure`). `FairApplyInput.lowerCall`
restates exactly that with the action certificate's `Input.lower`, whose
binder environment is `bindParameters`: the `j`-th actual's term bound to the
`j`-th parameter's declaration identity. A name in the body denotes an actual
only when the resolver resolved it to that parameter, so the instantiation is
simultaneous and capture-free: actuals are never re-read in the callee's
scope.

**The call scope.** `CallScope` packages what a call reads: the caller's
resolved input and the recorded callees. `lowerCall`, `checkCall`,
`denoteCallWith` and `denoteCall` are defined once on it; the
`FairApplyInput` functions of the same names are those of
`FairApplyInput.calls`, and `SpecApply` uses the same scope for direct calls
in `Init` and `Next` bodies.

**One clause checker.** `FairApplyInput.certifiesClause` checks one compiled
clause: the kind, the action (`checkAction`) and the subscript. The infix walk
(`certifiesRev`) and the bulleted walk (`certifiesItems`) both use it.

**Meaning.** A call means the callee's body denoted with the parameters bound
to the actuals' meanings (`denoteCall` through `denoteCallWith`, which reads
the callee and the argument meanings only). Clause meanings are `FairMeaning`s,
so the reference formulas are the unchanged `fairClausesSpec` and
`fairBulletsSpec`.

**The unary API.** `FairCall` is left as it was. `FairAction.toApply` maps its
actions here, and `Thms` proves that every unary certificate is also a
certificate of this module with the same reference formula
(`CertifiedFairCalls.toApply`).

The parser, the resolver, the level check, the compiled lowering and any
exporter are outside the theorems. See
`docs/projects/logic/tla-pass-reference.md#fairness-of-calls-with-several-arguments`.
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.PassReference

open Resolution DataElab

universe u

/-! ## Parameters and actuals -/

/-- The fragment shapes with no prime: state-level actuals. -/
def Shape.isState : Shape → Bool
  | .name | .numeral _ => true
  | .postfix _ => false
  | .prefix operand => operand.isState
  | .infix left right => left.isState && right.isState
  | .letIn definition body => definition.isState && body.isState

/-- The declaration identity of parameter `index` of the definition at `home`. -/
def parameterId (home : Site) (index : Nat) : BindingId := .declared (home.child (.parameter index))

/-- Bind the values to the parameters `from`, `from + 1`, … of the definition at
`home`, in order: the binder environment of a call. -/
def bindParameters {α : Type u} (home : Site) : Nat → List α → List (BindingId × α)
  | _, [] => []
  | index, value :: values => (parameterId home index, value) :: bindParameters home (index + 1) values

/-! ## The resolved input -/

/-- The action of one fairness clause: a name, or a call with its actuals,
each with the site it sits at. -/
inductive FairApplyAction where
  | named (id : BindingId)
  | call (callee : BindingId) (arguments : List (Site × Shape))
  deriving DecidableEq, Repr

/-- One resolved fairness clause. -/
structure FairApplyClause where
  kind : Surface.Fairness
  action : FairApplyAction
  /-- The fairness subscript components, each at its own site. -/
  subscript : List (Site × Shape)
  deriving Repr

/-- `Fair == Safe /\ F₁ /\ … /\ Fₖ` (infix or bulleted) as the resolver left it. -/
structure FairApplyInput where
  /-- The selected definition. -/
  spec : Input
  /-- The declaration `Safe` resolves to. -/
  safe : BindingId
  /-- `Safe`, read by `SpecInput.ofRegistry`. -/
  safety : SpecInput
  /-- The clauses, in source order. -/
  clauses : List FairApplyClause
  /-- The first-order definitions of the module, by declaration identity, with
  their home site, their number of expression parameters and their parsed
  body. They share `spec`'s reference table. -/
  callees : List (BindingId × Site × Nat × Surface.Expr)
  deriving Repr

/-- Read the arguments of a call at `site` from argument `index` on: each an
expression whose shape is state-level, at `.argument index`. -/
def FairApplyInput.argumentsAt (site : Site) : Nat → List Surface.OpArg → Option (List (Site × Shape))
  | _, [] => some []
  | index, .expr actual :: args => do
    let shape ← Shape.ofSurface actual
    unless shape.isState do none
    let rest ← FairApplyInput.argumentsAt site (index + 1) args
    return (site.child (.argument index), shape) :: rest
  | _, _ :: _ => none

/-- Read a clause's action at `site`: a name, or a call with at least one
argument. -/
def FairApplyInput.actionAt (spec : Input) (site : Site) : Surface.Expr → Option FairApplyAction
  | .ref (.operator _) [] [] => (spec.target site.path).map .named
  | .ref (.operator _) (arg :: args) [] => do
    let callee ← spec.target site.path
    let arguments ← FairApplyInput.argumentsAt site 0 (arg :: args)
    return .call callee arguments
  | _ => none

/-- Read one clause at `site`: the subscript at `.operand 0`, the action at
`.operand 1`. -/
def FairApplyInput.clauseAt (spec : Input) (site : Site) : Surface.Expr → Option FairApplyClause
  | .fairness kind subscript action => do
    let action ← FairApplyInput.actionAt spec (site.child (.operand 1)) action
    let subscript ← Input.subscriptAt (site.child (.operand 0)) subscript
    return ⟨kind, action, subscript⟩
  | _ => none

/-- Read a left-nested chain `((Safe /\ F₁) /\ …) /\ Fₖ` at `site`. -/
def FairApplyInput.chain (spec : Input) : Site → Surface.Expr → Option (BindingId × List FairApplyClause)
  | site, .ref (.operator _) [] [] => (spec.target site.path).map (·, [])
  | site, .infix _ left right => do
    unless spec.op site.path = some (.logic .and) do none
    let clause ← FairApplyInput.clauseAt spec (site.child (.operand 1)) right
    let (safe, clauses) ← FairApplyInput.chain spec (site.child (.operand 0)) left
    return (safe, clauses ++ [clause])
  | _, _ => none

/-- Read `Safe /\ F₁ /\ … /\ Fₖ` from a resolved definition, with `k ≥ 1`. -/
def FairApplyInput.parts (spec : Input) : Option (BindingId × List FairApplyClause) := do
  let (safe, clauses) ← FairApplyInput.chain spec (spec.home.child .body) spec.body
  if clauses.isEmpty then none else return (safe, clauses)

/-- Read the items of a bulleted list from item `index` on. -/
def FairApplyInput.bulletClauses (spec : Input) (site : Site) :
    Nat → List Surface.Expr → Option (List FairApplyClause)
  | _, [] => some []
  | index, item :: items => do
    let clause ← FairApplyInput.clauseAt spec (site.child (.operand index)) item
    let clauses ← FairApplyInput.bulletClauses spec site (index + 1) items
    return clause :: clauses

/-- Read the bulleted `/\ Safe /\ F₁ … /\ Fₖ` from a resolved definition. -/
def FairApplyInput.bulletParts (spec : Input) : Option (BindingId × List FairApplyClause) := do
  let .junction .conjunction (.ref (.operator _) [] [] :: items) := spec.body | none
  let site := spec.home.child .body
  let safe ← spec.target (site.child (.operand 0)).path
  let clauses ← FairApplyInput.bulletClauses spec site 1 items
  if clauses.isEmpty then none else return (safe, clauses)

/-- A first-order definition: a declared operator whose binding has `n ≥ 1`
slots, all expression slots, with `n` and its parsed body at `[.unit i]`. -/
def FairApplyInput.calleeOf (registry : CheckedRegistry) : BindingId → Option (Site × Nat × Surface.Expr)
  | .builtin _ => none
  | .declared home => do
    let mod ← registry.moduleAt home.moduleId
    let binding ← mod.bindings.find? fun binding => binding.id = .declared home
    unless binding.kind = .operator ∧ binding.slots ≠ [] ∧
        binding.slots = List.replicate binding.slots.length .expression do none
    let source ← mod.source
    let [.unit index] := home.path | none
    let .definition (.operator _ _ body) ← source.units[index]? | none
    return (home, binding.slots.length, body)

/-- The first-order definitions of a module, each read by `calleeOf`. -/
def FairApplyInput.moduleCallees (registry : CheckedRegistry) (moduleId : ModuleId) :
    List (BindingId × Site × Nat × Surface.Expr) :=
  match (registry.moduleAt moduleId).bind (·.source) with
  | none => []
  | some source => (List.range source.units.length).filterMap fun index =>
    let id : BindingId := .declared ⟨moduleId, [.unit index]⟩
    (FairApplyInput.calleeOf registry id).map fun entry => (id, entry)

/-- Complete parts read from `spec`: `Safe` must be a definition of the same
module, read by `SpecInput.ofRegistry`. -/
def FairApplyInput.ofParts (registry : CheckedRegistry) (spec : Input) :
    Option (BindingId × List FairApplyClause) → Option FairApplyInput
  | none => none
  | some (safe, clauses) => do
    let .declared home := safe | none
    unless home.moduleId = spec.home.moduleId do none
    let safety ← SpecInput.ofRegistry registry safe
    return ⟨spec, safe, safety, clauses, FairApplyInput.moduleCallees registry spec.home.moduleId⟩

/-- The selected infix definition with its parts. -/
def FairApplyInput.ofRegistry (registry : CheckedRegistry) (id : BindingId) : Option FairApplyInput := do
  let spec ← Input.ofRegistry registry id
  FairApplyInput.ofParts registry spec (FairApplyInput.parts spec)

/-- The selected bulleted definition with its parts. -/
def FairApplyInput.ofRegistryBullets (registry : CheckedRegistry) (id : BindingId) :
    Option FairApplyInput := do
  let spec ← Input.ofRegistry registry id
  FairApplyInput.ofParts registry spec (FairApplyInput.bulletParts spec)

/-- The module definitions recorded with `Safe`, read with the selected
definition's reference table: the context of a named action. -/
def FairApplyInput.actions (input : FairApplyInput) : SpecInput :=
  { input.safety with spec := input.spec }

/-! ## Calls -/

/-- The context of a first-order call: the caller's resolved input, whose
reference table reads the actuals and every callee body, and the recorded
first-order definitions of its module (`moduleCallees`). The fairness clauses
of this module and the direct calls of `SpecApply` both apply calls in a
`CallScope`. -/
structure CallScope where
  caller : Input
  callees : List (BindingId × Site × Nat × Surface.Expr)
  deriving Repr

/-- The resolved input of a recorded callee of the caller's module, read with
the caller's reference table, and its number of parameters. -/
def CallScope.callee (scope : CallScope) (id : BindingId) : Option (Input × Nat) :=
  match scope.callees.lookup id with
  | none => none
  | some (home, arity, body) =>
    if id = .declared home ∧ home.moduleId = scope.caller.home.moduleId then
      some ({ scope.caller with home, body }, arity)
    else none

/-- The call scope of the selected definition. -/
def FairApplyInput.calls (input : FairApplyInput) : CallScope := ⟨input.spec, input.callees⟩

/-- The resolved input of a recorded callee of the selected module, read with
the selected definition's reference table, and its number of parameters. -/
def FairApplyInput.callee (input : FairApplyInput) (id : BindingId) : Option (Input × Nat) :=
  input.calls.callee id

/-! ## The certificate -/

section Check

variable {signature : ExternalSignature}

/-- Lower each actual at its own site with no binder in scope. -/
def Input.lowerArguments (input : Input) (arguments : List (Site × Shape)) : Option (List (Term signature)) :=
  arguments.mapM fun (site, shape) => input.lower [] site shape

/-- The lowering of a call, restated: every actual state-level, exactly as
many actuals as the callee has parameters, each actual lowered at its site,
then the callee's body at its home with all parameters bound at once. -/
def CallScope.lowerCall (scope : CallScope) (callee : BindingId) (arguments : List (Site × Shape)) :
    Option (Term signature) :=
  if arguments.all (·.2.isState) then
    match scope.callee callee with
    | none => none
    | some (body, arity) =>
      if arguments.length = arity then
        match scope.caller.lowerArguments arguments, Shape.ofSurface body.body with
        | some terms, some shape => body.lower (bindParameters body.home 0 terms) (body.home.child .body) shape
        | _, _ => none
      else none
  else none

/-- A compiled predicate is a call: one data term that is exactly `lowerCall`. -/
def CallScope.checkCall (scope : CallScope) (callee : BindingId) (arguments : List (Site × Shape)) :
    DataElab.Temporal.Predicate signature → Bool
  | .data e =>
    match scope.lowerCall callee arguments with
    | some lowered => Term.sameCore lowered e.term
    | none => false
  | _ => false

/-- `CallScope.lowerCall` in the selected definition's call scope. -/
def FairApplyInput.lowerCall (input : FairApplyInput) (callee : BindingId) (arguments : List (Site × Shape)) :
    Option (Term signature) :=
  input.calls.lowerCall callee arguments

/-- Check a compiled fairness action against a resolved action: a named action
as `SpecInput.checkDefinition` checks it, a call as `CallScope.checkCall`. -/
def FairApplyInput.checkAction (input : FairApplyInput) :
    FairApplyAction → DataElab.Temporal.Predicate signature → Bool
  | .named id, p => input.actions.checkDefinition input.actions.fuel id p
  | .call callee arguments, p => input.calls.checkCall callee arguments p

/-- The clause checker shared by the infix and bulleted walks. -/
def FairApplyInput.certifiesClause (input : FairApplyInput) (clause : FairApplyClause)
    (kind : Surface.Fairness) (p : DataElab.Temporal.Predicate signature)
    (observation : DataElab.Temporal.Observation signature) : Bool :=
  sameFairness kind clause.kind && input.checkAction clause.action p &&
    input.spec.checkObservation clause.subscript observation

/-- Check a left-nested chain from the outside in, against the clauses in
reverse source order; the innermost left operand is the certified form of
`Safe`. -/
def FairApplyInput.certifiesRev (input : FairApplyInput) :
    List FairApplyClause → DataElab.Temporal.Form signature → Bool
  | [], safe => input.safe == .declared input.safety.spec.home && input.safety.certifies safe
  | clause :: rest, .binary .and left (.fairness kind p observation) =>
    input.certifiesClause clause kind p observation && input.certifiesRev rest left
  | _ :: _, _ => false

/-- The compiled infix form: the certified safety form, conjoined left to
right with one compiled clause per resolved clause. -/
def FairApplyInput.certifies (input : FairApplyInput) (form : DataElab.Temporal.Form signature) : Bool :=
  input.certifiesRev input.clauses.reverse form

/-- Check compiled list items against the clauses, one to one and in order. -/
def FairApplyInput.certifiesItems (input : FairApplyInput) :
    List FairApplyClause → List (DataElab.Temporal.Form signature) → Bool
  | [], [] => true
  | clause :: clauses, .fairness kind p observation :: items =>
    input.certifiesClause clause kind p observation && input.certifiesItems clauses items
  | _, _ => false

/-- The compiled bulleted form: a conjunction list of the certified safety
form and one compiled clause per resolved clause. -/
def FairApplyInput.certifiesBullets (input : FairApplyInput) : DataElab.Temporal.Form signature → Bool
  | .junction .conjunction (safe :: items) =>
    input.safe == .declared input.safety.spec.home && input.safety.certifies safe &&
      input.certifiesItems input.clauses items
  | _ => false

end Check

/-! ## Reference meaning -/

section Meaning

variable {V : Type u} (ops : DataOperations V) (B : Booleans V) (rigid : BindingId → V)

/-- Denote each actual at its own site with no binder in scope. -/
noncomputable def Input.denoteArguments (input : Input) (arguments : List (Site × Shape)) :
    Option (List (Meaning V)) :=
  arguments.mapM fun (site, shape) => input.denote ops B rigid [] site shape

/-- The callee's body, denoted with its parameters bound to `actuals`, all at
once. This reads the callee and the actuals' meanings only; it is `none`
unless there is exactly one meaning per parameter. -/
noncomputable def CallScope.denoteCallWith (scope : CallScope) (callee : BindingId)
    (actuals : List (Meaning V)) : Option (Meaning V) :=
  match scope.callee callee with
  | none => none
  | some (body, arity) =>
    if actuals.length = arity then
      match Shape.ofSurface body.body with
      | none => none
      | some shape => body.denote ops B rigid (bindParameters body.home 0 actuals) (body.home.child .body) shape
    else none

/-- The reference meaning of a call: the state-level actuals denoted at their
sites in the caller's scope, passed to `denoteCallWith`. -/
noncomputable def CallScope.denoteCall (scope : CallScope) (callee : BindingId)
    (arguments : List (Site × Shape)) : Option (Meaning V) :=
  if arguments.all (·.2.isState) then
    (scope.caller.denoteArguments ops B rigid arguments).bind (scope.denoteCallWith ops B rigid callee)
  else none

/-- `CallScope.denoteCallWith` in the selected definition's call scope. -/
noncomputable def FairApplyInput.denoteCallWith (input : FairApplyInput) (callee : BindingId)
    (actuals : List (Meaning V)) : Option (Meaning V) :=
  input.calls.denoteCallWith ops B rigid callee actuals

/-- `CallScope.denoteCall` in the selected definition's call scope. -/
noncomputable def FairApplyInput.denoteCall (input : FairApplyInput) (callee : BindingId)
    (arguments : List (Site × Shape)) : Option (Meaning V) :=
  input.calls.denoteCall ops B rigid callee arguments

/-- The reference meaning of a clause's action. -/
noncomputable def FairApplyInput.denoteAction (input : FairApplyInput) : FairApplyAction → Option (Meaning V)
  | .named id => input.actions.denoteDefinition ops B rigid input.actions.fuel id
  | .call callee arguments => input.denoteCall ops B rigid callee arguments

/-- The reference meanings of a list of clauses. -/
noncomputable def FairApplyInput.denoteClauses (input : FairApplyInput) (clauses : List FairApplyClause) :
    Option (List (FairMeaning V)) :=
  clauses.mapM fun clause => do
    let action ← input.denoteAction ops B rigid clause.action
    let observation ← input.spec.denoteObservation ops B rigid clause.subscript
    return ⟨clause.kind, action, observation⟩

/-- The reference meanings of `Init`, `Next`, the box subscript and every clause. -/
noncomputable def FairApplyInput.denoteParts (input : FairApplyInput) :
    Option (Meaning V × Meaning V × List (Meaning V) × List (FairMeaning V)) := do
  let (init, next, observation) ← input.safety.denoteParts ops B rigid
  let clauses ← input.denoteClauses ops B rigid input.clauses
  return (init, next, observation, clauses)

/-- The infix reference formula of a resolved input. -/
noncomputable def FairApplyInput.denote (input : FairApplyInput) : Option (Formula (BindingId → V)) :=
  (input.denoteParts ops B rigid).map fun (init, next, observation, clauses) =>
    fairClausesSpec B init next observation clauses

/-- The bulleted reference formula of a resolved input. -/
noncomputable def FairApplyInput.denoteBullets (input : FairApplyInput) : Option (Formula (BindingId → V)) :=
  (input.denoteParts ops B rigid).map fun (init, next, observation, clauses) =>
    fairBulletsSpec B init next observation clauses

/-- The infix reference formula of the definition `id` in a resolved registry. -/
noncomputable def denoteFairApply (registry : CheckedRegistry) (id : BindingId) :
    Option (Formula (BindingId → V)) :=
  (FairApplyInput.ofRegistry registry id).bind (FairApplyInput.denote ops B rigid)

/-- The bulleted reference formula of the definition `id` in a resolved registry. -/
noncomputable def denoteFairApplyBullets (registry : CheckedRegistry) (id : BindingId) :
    Option (Formula (BindingId → V)) :=
  (FairApplyInput.ofRegistryBullets registry id).bind (FairApplyInput.denoteBullets ops B rigid)

end Meaning

/-! ## Certified compiled formulas -/

/-- A compiled infix formula bound to the resolved input it was selected
from, with the structural check of its form against that input. -/
structure CertifiedFairApply (registry : CheckedRegistry) (signature : ExternalSignature) (id : BindingId) where
  formula : DataElab.Temporal.CheckedFormula signature
  input : FairApplyInput
  selected : FairApplyInput.ofRegistry registry id = some input
  certified : input.certifies formula.form = true

/-- Check a compiled formula against the infix definition it was selected from. -/
def certifyFairApply {signature : ExternalSignature} (registry : CheckedRegistry) (id : BindingId)
    (formula : DataElab.Temporal.CheckedFormula signature) : Option (CertifiedFairApply registry signature id) :=
  match selected : FairApplyInput.ofRegistry registry id with
  | none => none
  | some input =>
    if certified : input.certifies formula.form = true then some ⟨formula, input, selected, certified⟩
    else none

/-- Run the compiled formula lowering, then check its output. The compiled
result and its diagnostics are those of `DataElab.Temporal.lowerFormula`. -/
def lowerFairApplyCertified (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (signature : ExternalSignature) (maxDepth : Nat) (id : BindingId) :
    Except DataElab.Temporal.Diagnostic
      (DataElab.Temporal.CheckedFormula signature × Option (CertifiedFairApply registry signature id)) := do
  let formula ← DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id
  return (formula, certifyFairApply registry id formula)

/-- A compiled bulleted formula bound to the resolved input it was selected
from, with the structural check of its form against that input. -/
structure CertifiedFairApplyBullets (registry : CheckedRegistry) (signature : ExternalSignature)
    (id : BindingId) where
  formula : DataElab.Temporal.CheckedFormula signature
  input : FairApplyInput
  selected : FairApplyInput.ofRegistryBullets registry id = some input
  certified : input.certifiesBullets formula.form = true

/-- Check a compiled formula against the bulleted definition it was selected from. -/
def certifyFairApplyBullets {signature : ExternalSignature} (registry : CheckedRegistry) (id : BindingId)
    (formula : DataElab.Temporal.CheckedFormula signature) :
    Option (CertifiedFairApplyBullets registry signature id) :=
  match selected : FairApplyInput.ofRegistryBullets registry id with
  | none => none
  | some input =>
    if certified : input.certifiesBullets formula.form = true then some ⟨formula, input, selected, certified⟩
    else none

/-- Run the compiled formula lowering, then check its output against the
bulleted shape. -/
def lowerFairApplyBulletsCertified (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (signature : ExternalSignature) (maxDepth : Nat) (id : BindingId) :
    Except DataElab.Temporal.Diagnostic
      (DataElab.Temporal.CheckedFormula signature × Option (CertifiedFairApplyBullets registry signature id)) := do
  let formula ← DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id
  return (formula, certifyFairApplyBullets registry id formula)

/-! ## The unary actions, mapped -/

/-- A unary action of `FairCall`, as an action of this module. -/
def FairAction.toApply : FairAction → FairApplyAction
  | .named id => .named id
  | .call callee argument actual => .call callee [(argument, actual)]

/-- A unary clause of `FairCall`, as a clause of this module. -/
def FairActionClause.toApply (clause : FairActionClause) : FairApplyClause :=
  ⟨clause.kind, clause.action.toApply, clause.subscript⟩

/-- A unary input and an input of this module read from the same definition:
the same selected definition, `Safe` and safety part, the unary clauses
mapped by `toApply`, and every unary callee a callee of arity one. -/
def FairCallsInput.AgreesApply (input : FairCallsInput) (apply : FairApplyInput) : Prop :=
  apply.spec = input.spec ∧ apply.safe = input.safe ∧ apply.safety = input.safety ∧
    apply.clauses = input.clauses.map FairActionClause.toApply ∧
    ∀ callee body, input.callee callee = some body → apply.callee callee = some (body, 1)

end Silmaril.Logic.Temporal.TLA.PassReference
