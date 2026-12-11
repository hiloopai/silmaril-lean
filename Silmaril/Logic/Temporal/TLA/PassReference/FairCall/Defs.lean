module

public import Silmaril.Logic.Temporal.TLA.PassReference.FairClauses.Defs

/-!
# Pass to reference for fairness of a unary action call

This extends the fairness-clause certificates of `PassReference.FairClauses`
from named actions to one call `A(t)` per clause:

```
Fair == Safe /\ F₁ /\ … /\ Fₙ            or the bulleted   /\ Safe /\ F₁ … /\ Fₙ
```

where each `Fᵢ` is `WF_eᵢ(Aᵢ)` or `SF_eᵢ(Aᵢ)` of a named action as before, or
`WF_eᵢ(Aᵢ(t))` or `SF_eᵢ(Aᵢ(t))` with:

* `Aᵢ` a definition of the selected module with **exactly one** expression
  parameter (the resolver's binding has slots `[.expression]`), whose body is
  in the action fragment of `Input.lower` and calls no other definition, so it
  is not recursive;
* the call written with exactly one argument;
* the actual `t` a name or a natural-number literal (`Shape.isActual`): a
  variable, a constant, `TRUE`, `FALSE` or a numeral, read at the call site
  in the caller's scope.

The one-clause `Safe /\ WF_e(A(t))` is the chain with `n = 1`.

**The compiled call.** `DataElab.Temporal.lowerFormula` does not split a call
into predicate nodes. It lowers `A(t)` as one data term: the actual is lowered
at its own site `.argument 0` of the call, then the callee's body at its home
with the parameter `home.child (.parameter 0)` bound to that term
(`DataElab`'s `applyClosure`). `FairCallsInput.lowerCall` restates exactly
that with the action certificate's `Input.lower`, whose binder environment is
the substitution: the actual's term is bound to the parameter's declaration
identity, so a name in the body denotes the actual only when the resolver
resolved it to the parameter.

**One clause checker.** `FairCallsInput.certifiesClause` checks one compiled
clause against a resolved `FairActionClause`: the kind, the action
(`checkAction`: the unchanged `SpecInput.checkDefinition` for a named action,
the structural comparison with `lowerCall` for a call) and the subscript
(`Input.checkObservation`). The infix walk (`certifiesRev`, from the outside
in) and the bulleted walk (`certifiesItems`, one to one) both use it, and both
check `Safe` with the unchanged `SpecInput.certifies`. The readers share
`clauseAt`.

**Meaning.** A call means the callee's body denoted with the parameter bound
to the actual's meaning (`denoteCall`, through `denoteCallWith`). Clause
meanings are `FairMeaning`s, so the reference formulas are the unchanged
`fairClausesSpec` and `fairBulletsSpec`, and each clause tests its own
nonstuttering `ENABLED ⟨Aᵢ(t)⟩_eᵢ` (`fairEnabled`).

The `FairClauses`, `Fairness` and `Spec` APIs are unchanged. `Thms` proves that
a certified compiled formula is the reference formula in every interpretation,
that the call's meaning factors through the actual's meaning (capture-free
instantiation), and that a state actual makes the clause's enabledness test
the callee's body at the actual's current value. The parser, the resolver, the
level check, the compiled lowering and any exporter are outside the theorem.
See `docs/projects/logic/tla-pass-reference.md#fairness-of-action-calls`.
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.PassReference

open Resolution DataElab

universe u

/-! ## The resolved input -/

/-- The actuals the call fragment admits: a name or a natural-number literal.
At the call site no binder is in scope, so a name is a leaf. -/
def Shape.isActual : Shape → Bool
  | .name | .numeral _ => true
  | _ => false

/-- The action of one fairness clause: a name, or a call `A(t)` of a unary
definition with its actual at `argument`. -/
inductive FairAction where
  | named (id : BindingId)
  | call (callee : BindingId) (argument : Site) (actual : Shape)
  deriving DecidableEq, Repr

/-- One resolved `WF_e(A)`, `SF_e(A)`, `WF_e(A(t))` or `SF_e(A(t))` clause. -/
structure FairActionClause where
  kind : Surface.Fairness
  action : FairAction
  /-- The fairness subscript components, each at its own site. -/
  subscript : List (Site × Shape)
  deriving Repr

/-- `Fair == Safe /\ F₁ /\ … /\ Fₙ` (infix or bulleted) as the resolver left it. -/
structure FairCallsInput where
  /-- The selected definition. -/
  spec : Input
  /-- The declaration `Safe` resolves to. -/
  safe : BindingId
  /-- `Safe`, read by `SpecInput.ofRegistry`. -/
  safety : SpecInput
  /-- The clauses, in source order. -/
  clauses : List FairActionClause
  /-- The unary definitions of the module, by declaration identity, with their
  home site and parsed body. They share `spec`'s reference table. -/
  callees : List (BindingId × Site × Surface.Expr)
  deriving Repr

/-- Read a clause's action at `site`: a name, or a call with exactly one
argument, whose actual is a name or a literal. -/
def FairCallsInput.actionAt (spec : Input) (site : Site) : Surface.Expr → Option FairAction
  | .ref (.operator _) [] [] => (spec.target site.path).map .named
  | .ref (.operator _) [.expr actual] [] => do
    let callee ← spec.target site.path
    let shape ← Shape.ofSurface actual
    if shape.isActual then some (.call callee (site.child (.argument 0)) shape) else none
  | _ => none

/-- Read one clause at `site`. In `WF_e(A)` the subscript sits at `.operand 0`
and the action at `.operand 1`. -/
def FairCallsInput.clauseAt (spec : Input) (site : Site) : Surface.Expr → Option FairActionClause
  | .fairness kind subscript action => do
    let action ← FairCallsInput.actionAt spec (site.child (.operand 1)) action
    let subscript ← Input.subscriptAt (site.child (.operand 0)) subscript
    return ⟨kind, action, subscript⟩
  | _ => none

/-- Read a left-nested chain `((Safe /\ F₁) /\ …) /\ Fₙ` at `site`, as
`FairClausesInput.chain` does, with `clauseAt` for each clause. -/
def FairCallsInput.chain (spec : Input) : Site → Surface.Expr → Option (BindingId × List FairActionClause)
  | site, .ref (.operator _) [] [] => (spec.target site.path).map (·, [])
  | site, .infix _ left right => do
    unless spec.op site.path = some (.logic .and) do none
    let clause ← FairCallsInput.clauseAt spec (site.child (.operand 1)) right
    let (safe, clauses) ← FairCallsInput.chain spec (site.child (.operand 0)) left
    return (safe, clauses ++ [clause])
  | _, _ => none

/-- Read `Safe /\ F₁ /\ … /\ Fₙ` from a resolved definition, with `n ≥ 1`. -/
def FairCallsInput.parts (spec : Input) : Option (BindingId × List FairActionClause) := do
  let (safe, clauses) ← FairCallsInput.chain spec (spec.home.child .body) spec.body
  if clauses.isEmpty then none else return (safe, clauses)

/-- Read the items of a bulleted list from item `index` on, each a clause at
`.operand i` of the list's `site`. -/
def FairCallsInput.bulletClauses (spec : Input) (site : Site) :
    Nat → List Surface.Expr → Option (List FairActionClause)
  | _, [] => some []
  | index, item :: items => do
    let clause ← FairCallsInput.clauseAt spec (site.child (.operand index)) item
    let clauses ← FairCallsInput.bulletClauses spec site (index + 1) items
    return clause :: clauses

/-- Read the bulleted `/\ Safe /\ F₁ … /\ Fₙ` from a resolved definition, with
`n ≥ 1`, as `FairClausesInput.bulletParts` does. -/
def FairCallsInput.bulletParts (spec : Input) : Option (BindingId × List FairActionClause) := do
  let .junction .conjunction (.ref (.operator _) [] [] :: items) := spec.body | none
  let site := spec.home.child .body
  let safe ← spec.target (site.child (.operand 0)).path
  let clauses ← FairCallsInput.bulletClauses spec site 1 items
  if clauses.isEmpty then none else return (safe, clauses)

/-- A unary definition, read as `Input.ofRegistry` reads a nullary one: a
declared operator whose binding has exactly one expression slot, and its
parsed body at `[.unit i]`. -/
def FairCallsInput.calleeOf (registry : CheckedRegistry) : BindingId → Option (Site × Surface.Expr)
  | .builtin _ => none
  | .declared home => do
    let mod ← registry.moduleAt home.moduleId
    let binding ← mod.bindings.find? fun binding => binding.id = .declared home
    unless binding.kind = .operator ∧ binding.slots = [.expression] do none
    let source ← mod.source
    let [.unit index] := home.path | none
    let .definition (.operator _ _ body) ← source.units[index]? | none
    return (home, body)

/-- The unary definitions of a module, each read by `calleeOf`. -/
def FairCallsInput.moduleCallees (registry : CheckedRegistry) (moduleId : ModuleId) :
    List (BindingId × Site × Surface.Expr) :=
  match (registry.moduleAt moduleId).bind (·.source) with
  | none => []
  | some source => (List.range source.units.length).filterMap fun index =>
    let id : BindingId := .declared ⟨moduleId, [.unit index]⟩
    (FairCallsInput.calleeOf registry id).map fun (home, body) => (id, home, body)

/-- Complete parts read from `spec`: `Safe` must be a definition of the same
module, read by `SpecInput.ofRegistry`. -/
def FairCallsInput.ofParts (registry : CheckedRegistry) (spec : Input) :
    Option (BindingId × List FairActionClause) → Option FairCallsInput
  | none => none
  | some (safe, clauses) => do
    let .declared home := safe | none
    unless home.moduleId = spec.home.moduleId do none
    let safety ← SpecInput.ofRegistry registry safe
    return ⟨spec, safe, safety, clauses, FairCallsInput.moduleCallees registry spec.home.moduleId⟩

/-- The selected infix definition with its parts. -/
def FairCallsInput.ofRegistry (registry : CheckedRegistry) (id : BindingId) : Option FairCallsInput := do
  let spec ← Input.ofRegistry registry id
  FairCallsInput.ofParts registry spec (FairCallsInput.parts spec)

/-- The selected bulleted definition with its parts. -/
def FairCallsInput.ofRegistryBullets (registry : CheckedRegistry) (id : BindingId) : Option FairCallsInput := do
  let spec ← Input.ofRegistry registry id
  FairCallsInput.ofParts registry spec (FairCallsInput.bulletParts spec)

/-- The module definitions recorded with `Safe`, read with the selected
definition's reference table: the context of a named action. -/
def FairCallsInput.actions (input : FairCallsInput) : SpecInput :=
  { input.safety with spec := input.spec }

/-- The declaration identity of a unary definition's parameter. -/
def callParameter (home : Site) : BindingId := .declared (home.child (.parameter 0))

/-- The resolved input of a recorded callee of the selected module, read with
the selected definition's reference table. -/
def FairCallsInput.callee (input : FairCallsInput) (id : BindingId) : Option Input :=
  match input.callees.lookup id with
  | none => none
  | some (home, body) =>
    if id = .declared home ∧ home.moduleId = input.spec.home.moduleId then some { input.spec with home, body }
    else none

/-! ## The certificate -/

section Check

variable {signature : ExternalSignature}

/-- The lowering of a call, restated: the actual lowered at its site with no
binder in scope, then the callee's body at its home with the parameter bound
to that term. -/
def FairCallsInput.lowerCall (input : FairCallsInput) (callee : BindingId) (argument : Site)
    (actual : Shape) : Option (Term signature) :=
  if actual.isActual then
    match input.callee callee with
    | none => none
    | some body =>
      match input.spec.lower [] argument actual, Shape.ofSurface body.body with
      | some term, some shape => body.lower [(callParameter body.home, term)] (body.home.child .body) shape
      | _, _ => none
  else none

/-- Check a compiled fairness action against a resolved action: a named action
as `SpecInput.checkDefinition` checks it, a call as one data term that is
exactly `lowerCall`. -/
def FairCallsInput.checkAction (input : FairCallsInput) :
    FairAction → DataElab.Temporal.Predicate signature → Bool
  | .named id, p => input.actions.checkDefinition input.actions.fuel id p
  | .call callee argument actual, .data e =>
    match input.lowerCall callee argument actual with
    | some lowered => Term.sameCore lowered e.term
    | none => false
  | .call .., _ => false

/-- The clause checker shared by the infix and bulleted walks. -/
def FairCallsInput.certifiesClause (input : FairCallsInput) (clause : FairActionClause)
    (kind : Surface.Fairness) (p : DataElab.Temporal.Predicate signature)
    (observation : DataElab.Temporal.Observation signature) : Bool :=
  sameFairness kind clause.kind && input.checkAction clause.action p &&
    input.spec.checkObservation clause.subscript observation

/-- Check a left-nested chain from the outside in, against the clauses in
reverse source order; the innermost left operand is the certified form of
`Safe`. -/
def FairCallsInput.certifiesRev (input : FairCallsInput) :
    List FairActionClause → DataElab.Temporal.Form signature → Bool
  | [], safe => input.safe == .declared input.safety.spec.home && input.safety.certifies safe
  | clause :: rest, .binary .and left (.fairness kind p observation) =>
    input.certifiesClause clause kind p observation && input.certifiesRev rest left
  | _ :: _, _ => false

/-- The compiled form is the certified safety form of `Safe`, conjoined left
to right with one compiled clause per resolved clause, in source order. -/
def FairCallsInput.certifies (input : FairCallsInput) (form : DataElab.Temporal.Form signature) : Bool :=
  input.certifiesRev input.clauses.reverse form

/-- Check compiled list items against the clauses, one to one and in order. -/
def FairCallsInput.certifiesItems (input : FairCallsInput) :
    List FairActionClause → List (DataElab.Temporal.Form signature) → Bool
  | [], [] => true
  | clause :: clauses, .fairness kind p observation :: items =>
    input.certifiesClause clause kind p observation && input.certifiesItems clauses items
  | _, _ => false

/-- The compiled form is a conjunction list whose first item is the certified
safety form of `Safe` and whose later items are one compiled clause per
resolved clause, in source order. -/
def FairCallsInput.certifiesBullets (input : FairCallsInput) : DataElab.Temporal.Form signature → Bool
  | .junction .conjunction (safe :: items) =>
    input.safe == .declared input.safety.spec.home && input.safety.certifies safe &&
      input.certifiesItems input.clauses items
  | _ => false

end Check

/-! ## Reference meaning -/

section Meaning

variable {V : Type u} (ops : DataOperations V) (B : Booleans V) (rigid : BindingId → V)

/-- The callee's body, denoted with its parameter bound to `actual`. This is a
function of the callee alone: the actual enters only as a meaning. -/
noncomputable def FairCallsInput.denoteCallWith (input : FairCallsInput) (callee : BindingId)
    (actual : Meaning V) : Option (Meaning V) :=
  match input.callee callee with
  | none => none
  | some body =>
    match Shape.ofSurface body.body with
    | none => none
    | some shape => body.denote ops B rigid [(callParameter body.home, actual)] (body.home.child .body) shape

/-- The reference meaning of a call: the actual denoted at its site in the
caller's scope (no binder), passed to `denoteCallWith`. -/
noncomputable def FairCallsInput.denoteCall (input : FairCallsInput) (callee : BindingId)
    (argument : Site) (actual : Shape) : Option (Meaning V) :=
  if actual.isActual then
    (input.spec.denote ops B rigid [] argument actual).bind (input.denoteCallWith ops B rigid callee)
  else none

/-- The reference meaning of a clause's action. -/
noncomputable def FairCallsInput.denoteAction (input : FairCallsInput) : FairAction → Option (Meaning V)
  | .named id => input.actions.denoteDefinition ops B rigid input.actions.fuel id
  | .call callee argument actual => input.denoteCall ops B rigid callee argument actual

/-- The reference meanings of a list of clauses. -/
noncomputable def FairCallsInput.denoteClauses (input : FairCallsInput) (clauses : List FairActionClause) :
    Option (List (FairMeaning V)) :=
  clauses.mapM fun clause => do
    let action ← input.denoteAction ops B rigid clause.action
    let observation ← input.spec.denoteObservation ops B rigid clause.subscript
    return ⟨clause.kind, action, observation⟩

/-- The reference meanings of `Init`, `Next`, the box subscript and every clause. -/
noncomputable def FairCallsInput.denoteParts (input : FairCallsInput) :
    Option (Meaning V × Meaning V × List (Meaning V) × List (FairMeaning V)) := do
  let (init, next, observation) ← input.safety.denoteParts ops B rigid
  let clauses ← input.denoteClauses ops B rigid input.clauses
  return (init, next, observation, clauses)

/-- The infix reference formula of a resolved input. -/
noncomputable def FairCallsInput.denote (input : FairCallsInput) : Option (Formula (BindingId → V)) :=
  (input.denoteParts ops B rigid).map fun (init, next, observation, clauses) =>
    fairClausesSpec B init next observation clauses

/-- The bulleted reference formula of a resolved input. -/
noncomputable def FairCallsInput.denoteBullets (input : FairCallsInput) : Option (Formula (BindingId → V)) :=
  (input.denoteParts ops B rigid).map fun (init, next, observation, clauses) =>
    fairBulletsSpec B init next observation clauses

/-- The infix reference formula of the definition `id` in a resolved registry. -/
noncomputable def denoteFairCalls (registry : CheckedRegistry) (id : BindingId) :
    Option (Formula (BindingId → V)) :=
  (FairCallsInput.ofRegistry registry id).bind (FairCallsInput.denote ops B rigid)

/-- The bulleted reference formula of the definition `id` in a resolved registry. -/
noncomputable def denoteFairCallBullets (registry : CheckedRegistry) (id : BindingId) :
    Option (Formula (BindingId → V)) :=
  (FairCallsInput.ofRegistryBullets registry id).bind (FairCallsInput.denoteBullets ops B rigid)

end Meaning

/-! ## Certified compiled formulas -/

/-- A compiled infix formula bound to the resolved input it was selected
from, with the structural check of its form against that input. -/
structure CertifiedFairCalls (registry : CheckedRegistry) (signature : ExternalSignature) (id : BindingId) where
  formula : DataElab.Temporal.CheckedFormula signature
  input : FairCallsInput
  selected : FairCallsInput.ofRegistry registry id = some input
  certified : input.certifies formula.form = true

/-- Check a compiled formula against the infix definition it was selected from. -/
def certifyFairCalls {signature : ExternalSignature} (registry : CheckedRegistry) (id : BindingId)
    (formula : DataElab.Temporal.CheckedFormula signature) : Option (CertifiedFairCalls registry signature id) :=
  match selected : FairCallsInput.ofRegistry registry id with
  | none => none
  | some input =>
    if certified : input.certifies formula.form = true then some ⟨formula, input, selected, certified⟩
    else none

/-- Run the compiled formula lowering, then check its output. The compiled
result and its diagnostics are those of `DataElab.Temporal.lowerFormula` with
its default options; the certificate is `none` outside the admitted shape. -/
def lowerFairCallsCertified (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (signature : ExternalSignature) (maxDepth : Nat) (id : BindingId) :
    Except DataElab.Temporal.Diagnostic
      (DataElab.Temporal.CheckedFormula signature × Option (CertifiedFairCalls registry signature id)) := do
  let formula ← DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id
  return (formula, certifyFairCalls registry id formula)

/-- A compiled bulleted formula bound to the resolved input it was selected
from, with the structural check of its form against that input. -/
structure CertifiedFairCallBullets (registry : CheckedRegistry) (signature : ExternalSignature) (id : BindingId) where
  formula : DataElab.Temporal.CheckedFormula signature
  input : FairCallsInput
  selected : FairCallsInput.ofRegistryBullets registry id = some input
  certified : input.certifiesBullets formula.form = true

/-- Check a compiled formula against the bulleted definition it was selected from. -/
def certifyFairCallBullets {signature : ExternalSignature} (registry : CheckedRegistry) (id : BindingId)
    (formula : DataElab.Temporal.CheckedFormula signature) :
    Option (CertifiedFairCallBullets registry signature id) :=
  match selected : FairCallsInput.ofRegistryBullets registry id with
  | none => none
  | some input =>
    if certified : input.certifiesBullets formula.form = true then some ⟨formula, input, selected, certified⟩
    else none

/-- Run the compiled formula lowering, then check its output against the
bulleted shape. The compiled result and its diagnostics are those of
`DataElab.Temporal.lowerFormula` with its default options. -/
def lowerFairCallBulletsCertified (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (signature : ExternalSignature) (maxDepth : Nat) (id : BindingId) :
    Except DataElab.Temporal.Diagnostic
      (DataElab.Temporal.CheckedFormula signature × Option (CertifiedFairCallBullets registry signature id)) := do
  let formula ← DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id
  return (formula, certifyFairCallBullets registry id formula)

end Silmaril.Logic.Temporal.TLA.PassReference
