module

public import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Defs
public import Silmaril.Logic.Temporal.TLA.PassReference.FairApply.Defs

/-!
# Pass to reference for a safety specification whose actions call definitions

This extends the safety certificate of `PassReference.Spec` to

```
Spec == Init /\ [][Next]_<<e₁, …, eₙ>>
```

where the bodies of the named `Init` and `Next` (and of the nullary
definitions they expand) may apply first-order definitions directly, as in

```
move(p, q) == phase = p /\ phase' := q
Next       == move(0, 1) \/ move(3, 0)
```

* **Bodies.** `CallBody.read` reads a definition body as Boolean structure
  over leaves. A subtree in the fragment of `Shape.ofSurface` is a `.shape`
  leaf, checked and denoted exactly as in `Spec` (`Input.checkPredicate`,
  `Input.denotePredicate`, including the expansion of names to nullary
  definitions). Otherwise a node is `\lnot` or a binary operator whose
  meaning is read from the resolver at its site, or a **direct call**
  `A(t₁, …, tₙ)`, read by `FairApplyInput.actionAt`: an expression argument
  list of state-level actuals, each at `.argument j`.
* **Calls.** A direct call is checked and denoted in the `CallScope` of the
  definition it occurs in (`SpecApplyInput.scope`): the checked exact-arity,
  same-module application of `FairApply` (`CallScope.checkCall`,
  `CallScope.denoteCall`). The callee is a recorded first-order definition
  (`FairApplyInput.moduleCallees`: expression parameters only, so no
  higher-order calls) whose body is in the action fragment of `Input.lower`,
  so it calls nothing and the call structure is not recursive; all parameters
  are bound at once to the actuals, which are read in the caller's scope.
  Name expansion is bounded by the number of nullary definitions, as in `Spec`.
* **Meaning.** The reference formula is the unchanged `safety` of the
  meanings of `Init`, `Next` and the subscript.

* **Calls as operands.** `SpecCallInput` admits `Init` and `Next` that are
  themselves direct calls, `Start(0, 0) /\ [][Step(0, 1)]_<<x, y>>`: each
  operand is a name, checked as above, or a call in the scope of the selected
  definition. A call as `Init` needs a state-level callee
  (`CallScope.stateCallee`). `SpecCallInput.ofApply` reads a `SpecApply`
  input with named operands.

`SpecInput` and its certificate are unchanged: `SpecApplyInput.ofSpec`
extends a safety input with the module's callees, and `Thms` proves that every
`Spec` certificate is a certificate here with the same reference formula.

The parser, the resolver, the level check and the compiled lowering are
outside the theorems. See
`docs/projects/logic/tla-pass-reference.md#safety-specifications-with-calls` and
`#calls-as-the-specifications-operands`.
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.PassReference

open Resolution DataElab

universe u

/-! ## Bodies with direct calls -/

/-- A definition body as Boolean structure over fragment leaves and direct
calls. Which operator a node applies is read from the resolver at its site. -/
inductive CallBody where
  /-- A subtree in the fragment of `Shape.ofSurface`. -/
  | shape (shape : Shape)
  /-- A first-order call with its state-level actuals, each at its own site. -/
  | call (callee : BindingId) (arguments : List (Site × Shape))
  | not (operand : CallBody)
  | logic (left right : CallBody)
  deriving DecidableEq, Repr

/-- Read a body at `site`: a fragment subtree as one leaf; otherwise a call,
read by `FairApplyInput.actionAt`, or a prefix or infix node whose operands
are read in turn. Anything else is `none`. -/
def CallBody.read (input : Input) : Site → Surface.Expr → Option CallBody
  | site, expr@(.ref (.operator _) (_ :: _) []) =>
    match FairApplyInput.actionAt input site expr with
    | some (.call callee arguments) => some (.call callee arguments)
    | _ => none
  | site, expr@(.prefix _ operand) =>
    match Shape.ofSurface expr with
    | some leaf => some (.shape leaf)
    | none => (CallBody.read input (site.child (.operand 0)) operand).map .not
  | site, expr@(.infix _ left right) =>
    match Shape.ofSurface expr with
    | some leaf => some (.shape leaf)
    | none => do
      let left ← CallBody.read input (site.child (.operand 0)) left
      let right ← CallBody.read input (site.child (.operand 1)) right
      return .logic left right
  | _, expr => (Shape.ofSurface expr).map .shape

/-! ## The resolved input -/

/-- `Spec == Init /\ [][Next]_sub` as `SpecInput` reads it, with the
first-order definitions of its module. -/
structure SpecApplyInput where
  safety : SpecInput
  /-- The first-order definitions of the module, read by `FairApplyInput.moduleCallees`. -/
  callees : List (BindingId × Site × Nat × Surface.Expr)
  deriving Repr

/-- A safety input with the first-order definitions of its module. -/
def SpecApplyInput.ofSpec (registry : CheckedRegistry) (safety : SpecInput) : SpecApplyInput :=
  ⟨safety, FairApplyInput.moduleCallees registry safety.spec.home.moduleId⟩

/-- The selected definition, read as `SpecInput.ofRegistry` reads it. -/
def SpecApplyInput.ofRegistry (registry : CheckedRegistry) (id : BindingId) : Option SpecApplyInput :=
  (SpecInput.ofRegistry registry id).map (SpecApplyInput.ofSpec registry)

/-- The call scope of a definition body: calls read their actuals and callees
with the body's reference table. -/
def SpecApplyInput.scope (input : SpecApplyInput) (body : Input) : CallScope := ⟨body, input.callees⟩

/-! ## The certificate -/

section Check

variable {signature : ExternalSignature}

/-- Check a compiled predicate against a body: a leaf as `Input.checkPredicate`
checks it, a call as `CallScope.checkCall` in the body's scope, and `\lnot`
or a binary Boolean operator resolved at its site as the compiled lowering
splits it. -/
def SpecApplyInput.checkBody (input : SpecApplyInput) (body : Input)
    (expand : BindingId → DataElab.Temporal.Predicate signature → Bool) :
    Site → CallBody → DataElab.Temporal.Predicate signature → Bool
  | site, .shape shape, p => body.checkPredicate expand site shape p
  | _, .call callee arguments, p => (input.scope body).checkCall callee arguments p
  | site, .not operand, p =>
    match p, body.op site.path with
    | .neg q, some .not => input.checkBody body expand (site.child (.operand 0)) operand q
    | _, _ => false
  | site, .logic left right, p =>
    match p, body.op site.path with
    | .binary op l r, some (.logic op') =>
      op == op' && input.checkBody body expand (site.child (.operand 0)) left l &&
        input.checkBody body expand (site.child (.operand 1)) right r
    | _, _ => false

/-- Check a compiled predicate against a nullary module definition, expanding
at most `fuel` nested definitions. -/
def SpecApplyInput.checkDefinition (input : SpecApplyInput) :
    Nat → BindingId → DataElab.Temporal.Predicate signature → Bool
  | 0, _, _ => false
  | fuel + 1, id, p =>
    match input.safety.definition id with
    | none => false
    | some body =>
      match CallBody.read body (body.home.child .body) body.body with
      | none => false
      | some shape => input.checkBody body (input.checkDefinition fuel) (body.home.child .body) shape p

/-- The compiled form is `Init`'s predicate, conjoined with the box of
`Next`'s predicate under the subscript's observation. -/
def SpecApplyInput.certifies (input : SpecApplyInput) : DataElab.Temporal.Form signature → Bool
  | .binary .and (.state p) (.alwaysBracket q observation) =>
    input.checkDefinition input.safety.fuel input.safety.init p &&
      input.checkDefinition input.safety.fuel input.safety.next q &&
      input.safety.spec.checkObservation input.safety.subscript observation
  | _ => false

end Check

/-! ## Reference meaning -/

section Meaning

variable {V : Type u} (ops : DataOperations V) (B : Booleans V) (rigid : BindingId → V)

/-- The reference meaning of a body: a leaf's `Input.denotePredicate`, a
call's `CallScope.denoteCall` in the body's scope, or the resolved `\lnot` or
binary Boolean operator applied to the operands' meanings. -/
noncomputable def SpecApplyInput.denoteBody (input : SpecApplyInput) (body : Input)
    (expand : BindingId → Option (Meaning V)) : Site → CallBody → Option (Meaning V)
  | site, .shape shape => body.denotePredicate ops B rigid expand site shape
  | _, .call callee arguments => (input.scope body).denoteCall ops B rigid callee arguments
  | site, .not operand =>
    match body.op site.path with
    | some .not => (input.denoteBody body expand (site.child (.operand 0)) operand).map
        fun meaning current next => Booleans.negate B (meaning current next)
    | _ => none
  | site, .logic left right =>
    match body.op site.path with
    | some (.logic op) => do
      let left ← input.denoteBody body expand (site.child (.operand 0)) left
      let right ← input.denoteBody body expand (site.child (.operand 1)) right
      return fun current next => op.eval B (left current next) (right current next)
    | _ => none

/-- The reference meaning of a nullary module definition, expanding at most
`fuel` nested definitions. -/
noncomputable def SpecApplyInput.denoteDefinition (input : SpecApplyInput) :
    Nat → BindingId → Option (Meaning V)
  | 0, _ => none
  | fuel + 1, id =>
    match input.safety.definition id with
    | none => none
    | some body =>
      match CallBody.read body (body.home.child .body) body.body with
      | none => none
      | some shape =>
        input.denoteBody ops B rigid body (input.denoteDefinition fuel) (body.home.child .body) shape

/-- The reference meanings of `Init`, `Next` and the subscript. -/
noncomputable def SpecApplyInput.denoteParts (input : SpecApplyInput) :
    Option (Meaning V × Meaning V × List (Meaning V)) := do
  let init ← input.denoteDefinition ops B rigid input.safety.fuel input.safety.init
  let next ← input.denoteDefinition ops B rigid input.safety.fuel input.safety.next
  let observation ← input.safety.spec.denoteObservation ops B rigid input.safety.subscript
  return (init, next, observation)

/-- The reference safety formula of a resolved input. -/
noncomputable def SpecApplyInput.denote (input : SpecApplyInput) : Option (Formula (BindingId → V)) :=
  (input.denoteParts ops B rigid).map fun (init, next, observation) => PassReference.safety B init next observation

/-- The reference safety formula of the definition `id` in a resolved registry. -/
noncomputable def denoteSpecApply (registry : CheckedRegistry) (id : BindingId) :
    Option (Formula (BindingId → V)) :=
  (SpecApplyInput.ofRegistry registry id).bind (SpecApplyInput.denote ops B rigid)

end Meaning

/-! ## Certified compiled formulas -/

/-- A compiled formula bound to the resolved input it was selected from, with
the structural check of its form against that input. -/
structure CertifiedSpecApply (registry : CheckedRegistry) (signature : ExternalSignature) (id : BindingId) where
  formula : DataElab.Temporal.CheckedFormula signature
  input : SpecApplyInput
  selected : SpecApplyInput.ofRegistry registry id = some input
  certified : input.certifies formula.form = true

/-- Check a compiled formula against the definition it was selected from. -/
def certifySpecApply {signature : ExternalSignature} (registry : CheckedRegistry) (id : BindingId)
    (formula : DataElab.Temporal.CheckedFormula signature) : Option (CertifiedSpecApply registry signature id) :=
  match selected : SpecApplyInput.ofRegistry registry id with
  | none => none
  | some input =>
    if certified : input.certifies formula.form = true then some ⟨formula, input, selected, certified⟩
    else none

/-- Run the compiled formula lowering, then check its output. The compiled
result and its diagnostics are those of `DataElab.Temporal.lowerFormula`. -/
def lowerSpecApplyCertified (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (signature : ExternalSignature) (maxDepth : Nat) (id : BindingId) :
    Except DataElab.Temporal.Diagnostic
      (DataElab.Temporal.CheckedFormula signature × Option (CertifiedSpecApply registry signature id)) := do
  let formula ← DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id
  return (formula, certifySpecApply registry id formula)

/-! ## Calls as the specification's operands

`Init` and `Next` of `Init /\ [][Next]_sub` may themselves be direct calls,
as in `Start(0, 0) /\ [][Step(0, 1)]_<<x, y>>`. Each operand is read by
`FairApplyInput.actionAt`: a name, checked and denoted as the named bodies
above, or a call, checked and denoted by the same `CallScope` application in
the scope of the selected definition. `Init` must be state-level: a call as
`Init` needs a callee whose body has no prime (`CallScope.stateCallee`). The
reference formula is the unchanged `safety`. -/

/-- The declaration an operand resolves to: the name, or the callee. -/
def FairApplyAction.target : FairApplyAction → BindingId
  | .named id | .call id _ => id

/-- Read `Init /\ [][Next]_sub` from a resolved definition, where `Init` and
`Next` are each a name or a direct call with state-level actuals
(`FairApplyInput.actionAt`, so exactly the syntactic arguments, each an
expression, and no INSTANCE selector). `/\` and `[]` must resolve to the
built-in operators; the subscript is read as in `SpecInput.parts`. -/
def SpecCallInput.parts (spec : Input) : Option (FairApplyAction × FairApplyAction × List (Site × Shape)) := do
  let .infix _ init (.prefix .always (.action .square next subscript)) := spec.body | none
  let site := spec.home.child .body
  unless spec.op site.path = some (.logic .and) do none
  let box := site.child (.operand 1)
  unless spec.target box.path = some (.builtin (.symbol .prefix "[]")) do none
  let init ← FairApplyInput.actionAt spec (site.child (.operand 0)) init
  let bracket := box.child (.operand 0)
  let next ← FairApplyInput.actionAt spec (bracket.child (.operand 0)) next
  let subscript ← Input.subscriptAt (bracket.child (.operand 1)) subscript
  return (init, next, subscript)

/-- `Spec == Init /\ [][Next]_sub` whose operands are names or direct calls,
with the module's nullary and first-order definitions. -/
structure SpecCallInput where
  /-- The selected definition. -/
  spec : Input
  init : FairApplyAction
  next : FairApplyAction
  /-- The subscript components, each at its own site in `spec`. -/
  subscript : List (Site × Shape)
  /-- The nullary definitions of the module, read by `SpecInput.moduleDefinitions`. -/
  definitions : List (BindingId × Site × Surface.Expr)
  /-- The first-order definitions of the module, read by `FairApplyInput.moduleCallees`. -/
  callees : List (BindingId × Site × Nat × Surface.Expr)
  deriving Repr

/-- The selected definition with its operands and its module's definitions. -/
def SpecCallInput.ofRegistry (registry : CheckedRegistry) (id : BindingId) : Option SpecCallInput := do
  let spec ← Input.ofRegistry registry id
  let (init, next, subscript) ← SpecCallInput.parts spec
  return ⟨spec, init, next, subscript, SpecInput.moduleDefinitions registry spec.home.moduleId,
    FairApplyInput.moduleCallees registry spec.home.moduleId⟩

/-- The input as `SpecApply` reads named bodies. Only its definitions, call
scope and fuel are read here; its `init` and `next` are the operands' targets. -/
def SpecCallInput.bodies (input : SpecCallInput) : SpecApplyInput :=
  ⟨⟨input.spec, input.init.target, input.next.target, input.subscript, input.definitions⟩, input.callees⟩

/-- The call scope of the operands: the selected definition and the module's callees. -/
def SpecCallInput.scope (input : SpecCallInput) : CallScope := ⟨input.spec, input.callees⟩

/-- A `SpecApply` input, whose operands are names, as an input here. -/
def SpecCallInput.ofApply (input : SpecApplyInput) : SpecCallInput :=
  ⟨input.safety.spec, .named input.safety.init, .named input.safety.next, input.safety.subscript,
    input.safety.definitions, input.callees⟩

/-- The callee is recorded and its body is a state-level fragment shape (no prime). -/
def CallScope.stateCallee (scope : CallScope) (callee : BindingId) : Bool :=
  match scope.callee callee with
  | none => false
  | some (body, _) => (Shape.ofSurface body.body).any Shape.isState

section Check

variable {signature : ExternalSignature}

/-- Check a compiled predicate against an operand: a name as
`SpecApplyInput.checkDefinition` checks it, a call as `CallScope.checkCall` in
the operands' scope. With `state`, a call's callee must be state-level. -/
def SpecCallInput.checkOperand (input : SpecCallInput) (state : Bool) :
    FairApplyAction → DataElab.Temporal.Predicate signature → Bool
  | .named id, p => input.bodies.checkDefinition input.bodies.safety.fuel id p
  | .call callee arguments, p =>
    (!state || input.scope.stateCallee callee) && input.scope.checkCall callee arguments p

/-- The compiled form is `Init`'s predicate (a state-level operand),
conjoined with the box of `Next`'s predicate under the subscript's observation. -/
def SpecCallInput.certifies (input : SpecCallInput) : DataElab.Temporal.Form signature → Bool
  | .binary .and (.state p) (.alwaysBracket q observation) =>
    input.checkOperand true input.init p && input.checkOperand false input.next q &&
      input.spec.checkObservation input.subscript observation
  | _ => false

end Check

section Meaning

variable {V : Type u} (ops : DataOperations V) (B : Booleans V) (rigid : BindingId → V)

/-- The reference meaning of an operand: a name's `SpecApplyInput.denoteDefinition`,
or a call's `CallScope.denoteCall` in the operands' scope. With `state`, a
call's callee must be state-level. -/
noncomputable def SpecCallInput.denoteOperand (input : SpecCallInput) (state : Bool) :
    FairApplyAction → Option (Meaning V)
  | .named id => input.bodies.denoteDefinition ops B rigid input.bodies.safety.fuel id
  | .call callee arguments =>
    if !state || input.scope.stateCallee callee then input.scope.denoteCall ops B rigid callee arguments
    else none

/-- The reference meanings of `Init`, `Next` and the subscript. -/
noncomputable def SpecCallInput.denoteParts (input : SpecCallInput) :
    Option (Meaning V × Meaning V × List (Meaning V)) := do
  let init ← input.denoteOperand ops B rigid true input.init
  let next ← input.denoteOperand ops B rigid false input.next
  let observation ← input.spec.denoteObservation ops B rigid input.subscript
  return (init, next, observation)

/-- The reference safety formula of a resolved input. -/
noncomputable def SpecCallInput.denote (input : SpecCallInput) : Option (Formula (BindingId → V)) :=
  (input.denoteParts ops B rigid).map fun (init, next, observation) => PassReference.safety B init next observation

/-- The reference safety formula of the definition `id` in a resolved registry. -/
noncomputable def denoteSpecCall (registry : CheckedRegistry) (id : BindingId) :
    Option (Formula (BindingId → V)) :=
  (SpecCallInput.ofRegistry registry id).bind (SpecCallInput.denote ops B rigid)

end Meaning

/-- A compiled formula bound to the resolved input it was selected from, with
the structural check of its form against that input. -/
structure CertifiedSpecCall (registry : CheckedRegistry) (signature : ExternalSignature) (id : BindingId) where
  formula : DataElab.Temporal.CheckedFormula signature
  input : SpecCallInput
  selected : SpecCallInput.ofRegistry registry id = some input
  certified : input.certifies formula.form = true

/-- Check a compiled formula against the definition it was selected from. -/
def certifySpecCall {signature : ExternalSignature} (registry : CheckedRegistry) (id : BindingId)
    (formula : DataElab.Temporal.CheckedFormula signature) : Option (CertifiedSpecCall registry signature id) :=
  match selected : SpecCallInput.ofRegistry registry id with
  | none => none
  | some input =>
    if certified : input.certifies formula.form = true then some ⟨formula, input, selected, certified⟩
    else none

/-- Run the compiled formula lowering, then check its output. The compiled
result and its diagnostics are those of `DataElab.Temporal.lowerFormula`. -/
def lowerSpecCallCertified (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (signature : ExternalSignature) (maxDepth : Nat) (id : BindingId) :
    Except DataElab.Temporal.Diagnostic
      (DataElab.Temporal.CheckedFormula signature × Option (CertifiedSpecCall registry signature id)) := do
  let formula ← DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id
  return (formula, certifySpecCall registry id formula)

end Silmaril.Logic.Temporal.TLA.PassReference
