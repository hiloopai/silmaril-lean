module

public import Silmaril.Logic.Temporal.TLA.PassReference.Defs
public import Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Defs

/-!
# Pass to reference for a basic safety specification

This extends the action certificate of `PassReference.Defs` from one action to
the compiled temporal formula of a definition

```
Spec == Init /\ [][Next]_<<e₁, …, eₙ>>
```

as `DataElab.Temporal.lowerFormula` produces it. The compiled lowering is
private native code; this file states a total, kernel-visible check of its
output against the resolved input, and a reference meaning for that input.

* `SpecInput` is the resolved input. `SpecInput.ofRegistry` reads the selected
  definition with `Input.ofRegistry` and then, through the resolver's
  reference table rather than spellings, the declaration identities of `Init`
  and `Next`, the resolved `\land` and `[]`, and the subscript components at
  their sites (`SpecInput.parts`). It also records the module's nullary
  definitions, each as `Input.ofRegistry` reads it.
* Predicates are certified construct by construct (`Input.checkPredicate`):
  a data leaf must be exactly `Input.lower` of its node (the action
  certificate's check), `\lnot` and the four binary Boolean operators may be
  split as the compiled lowering splits them, and a name that resolves to a
  module definition is expanded to that definition's body at its home site.
  Expansion depth is bounded by the number of definitions.
* The reference meaning reuses `Input.denote` for every node it covers, and
  otherwise splits on the resolved Boolean operator or expands the definition
  (`Input.denotePredicate`). The safety formula is the Core
  `Formula.conj (.state init) (.alwaysBracket next observation)` (`safety`).
* `SpecInput.certifies` accepts exactly a compiled form
  `.binary .and (.state p) (.alwaysBracket q obs)` whose `p` certifies against
  `Init`, whose `q` certifies against `Next`, and whose observation certifies
  component by component against the subscript. `CertifiedSpec` packages a
  compiled formula with the selected input and the check, and
  `lowerSpecCertified` runs the unchanged compiled `lowerFormula`, then the check.

`Thms` proves that a certified compiled formula is the reference formula in
every interpretation. The parser, the resolver, the level check and the
compiled lowering are outside the theorem. See
`docs/projects/logic/tla-pass-reference.md#safety-specifications`.
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.PassReference

open Resolution DataElab

universe u

/-! ## The resolved safety input -/

/-- `Spec == Init /\ [][Next]_sub` as the resolver left it. -/
structure SpecInput where
  /-- The selected definition. -/
  spec : Input
  /-- The declaration the left conjunct resolves to. -/
  init : BindingId
  /-- The declaration the box-action body resolves to. -/
  next : BindingId
  /-- The subscript components, each at its own site in `spec`. -/
  subscript : List (Site × Shape)
  /-- The nullary definitions of the module, by declaration identity, with
  their home site and parsed body. They share `spec`'s reference table. -/
  definitions : List (BindingId × Site × Surface.Expr)
  deriving Repr

/-- Read `Init /\ [][Next]_sub` from a resolved definition. `Init` and `Next`
are names; `/\` and `[]` must resolve to the built-in operators; `sub` is a
tuple, whose components sit at `.operand i`, or a single expression. -/
def SpecInput.parts (spec : Input) : Option (BindingId × BindingId × List (Site × Shape)) := do
  let .infix _ (.ref (.operator _) [] [])
      (.prefix .always (.action .square (.ref (.operator _) [] []) subscript)) := spec.body | none
  let site := spec.home.child .body
  unless spec.op site.path = some (.logic .and) do none
  let box := site.child (.operand 1)
  unless spec.target box.path = some (.builtin (.symbol .prefix "[]")) do none
  let init ← spec.target (site.child (.operand 0)).path
  let bracket := box.child (.operand 0)
  let next ← spec.target (bracket.child (.operand 0)).path
  let observed := bracket.child (.operand 1)
  let subscript ← match subscript with
    | .tuple items => items.zipIdx.mapM fun (item, index) =>
        (Shape.ofSurface item).map fun shape => (observed.child (.operand index), shape)
    | expr => (Shape.ofSurface expr).map fun shape => [(observed, shape)]
  return (init, next, subscript)

/-- The nullary definitions of a module, each read by `Input.ofRegistry`. -/
def SpecInput.moduleDefinitions (registry : CheckedRegistry) (moduleId : ModuleId) :
    List (BindingId × Site × Surface.Expr) :=
  match (registry.moduleAt moduleId).bind (·.source) with
  | none => []
  | some source => (List.range source.units.length).filterMap fun index =>
    let id : BindingId := .declared ⟨moduleId, [.unit index]⟩
    (Input.ofRegistry registry id).map fun input => (id, input.home, input.body)

/-- The selected definition, read as `Input.ofRegistry` reads it, with its parts. -/
def SpecInput.ofRegistry (registry : CheckedRegistry) (id : BindingId) : Option SpecInput := do
  let spec ← Input.ofRegistry registry id
  let (init, next, subscript) ← SpecInput.parts spec
  return ⟨spec, init, next, subscript, SpecInput.moduleDefinitions registry spec.home.moduleId⟩

/-- The resolved input of a module definition. -/
def SpecInput.definition (input : SpecInput) (id : BindingId) : Option Input :=
  (input.definitions.lookup id).map fun (home, body) => { input.spec with home, body }

/-- The expansion depth: every chain of distinct definitions fits. -/
def SpecInput.fuel (input : SpecInput) : Nat := input.definitions.length

/-! ## The certificate -/

section Check

variable {signature : ExternalSignature}

/-- `term` is the fragment lowering of `shape` at `site`, with no LET binder in scope. -/
def Input.certifiesAt (input : Input) (site : Site) (shape : Shape) (term : Term signature) : Bool :=
  match input.lower [] site shape with
  | some lowered => Term.sameCore lowered term
  | none => false

/-- A compiled data leaf is exactly the fragment lowering of its node. -/
def Input.certifiesData (input : Input) (site : Site) (shape : Shape) :
    DataElab.Temporal.Predicate signature → Bool
  | .data expression => input.certifiesAt site shape expression.term
  | _ => false

/-- Check a compiled predicate against `shape` at `site`. A node is either a
certified data leaf, or a split `\lnot` or binary Boolean operator resolved at
its site, or a name, resolved to no leaf, that `expand` certifies. -/
def Input.checkPredicate (input : Input) (expand : BindingId → DataElab.Temporal.Predicate signature → Bool) :
    Site → Shape → DataElab.Temporal.Predicate signature → Bool
  | site, .name, p => input.certifiesData site .name p ||
    match input.target site.path with
    | some id => (input.leaf id).isNone && expand id p
    | none => false
  | site, .prefix operand, p => input.certifiesData site (.prefix operand) p ||
    match p, input.op site.path with
    | .neg q, some .not => input.checkPredicate expand (site.child (.operand 0)) operand q
    | _, _ => false
  | site, .infix left right, p => input.certifiesData site (.infix left right) p ||
    match p, input.op site.path with
    | .binary op l r, some (.logic op') =>
      op == op' && input.checkPredicate expand (site.child (.operand 0)) left l &&
        input.checkPredicate expand (site.child (.operand 1)) right r
    | _, _ => false
  | site, shape, p => input.certifiesData site shape p

/-- Check a compiled predicate against a module definition, expanding at most
`fuel` nested definitions. -/
def SpecInput.checkDefinition (input : SpecInput) :
    Nat → BindingId → DataElab.Temporal.Predicate signature → Bool
  | 0, _, _ => false
  | fuel + 1, id, p =>
    match input.definition id with
    | none => false
    | some body =>
      match Shape.ofSurface body.body with
      | none => false
      | some shape => body.checkPredicate (input.checkDefinition fuel) (body.home.child .body) shape p

/-- Check a compiled observation, component by component. -/
def Input.checkObservation (input : Input) :
    List (Site × Shape) → DataElab.Temporal.Observation signature → Bool
  | [], [] => true
  | (site, shape) :: rest, e :: es => input.certifiesAt site shape e.term && input.checkObservation rest es
  | _, _ => false

/-- The compiled form is `Init`'s predicate, conjoined with the box of
`Next`'s predicate under the subscript's observation. -/
def SpecInput.certifies (input : SpecInput) : DataElab.Temporal.Form signature → Bool
  | .binary .and (.state p) (.alwaysBracket q observation) =>
    input.checkDefinition input.fuel input.init p && input.checkDefinition input.fuel input.next q &&
      input.spec.checkObservation input.subscript observation
  | _ => false

end Check

/-! ## Reference meaning -/

section Meaning

variable {V : Type u}

/-- The reference meaning of a predicate node: `Input.denote` where it
covers the node; otherwise the resolved `\lnot` or binary Boolean operator
applied to the operands' meanings, or a name's definition through `expand`. -/
noncomputable def Input.denotePredicate (ops : DataOperations V) (B : Booleans V) (rigid : BindingId → V)
    (input : Input) (expand : BindingId → Option (Meaning V)) : Site → Shape → Option (Meaning V)
  | site, .name => (input.denote ops B rigid [] site .name).or ((input.target site.path).bind expand)
  | site, .prefix operand => (input.denote ops B rigid [] site (.prefix operand)).or
    (match input.op site.path with
    | some .not => (input.denotePredicate ops B rigid expand (site.child (.operand 0)) operand).map
        fun meaning current next => Booleans.negate B (meaning current next)
    | _ => none)
  | site, .infix left right => (input.denote ops B rigid [] site (.infix left right)).or
    (match input.op site.path with
    | some (.logic op) => do
      let left ← input.denotePredicate ops B rigid expand (site.child (.operand 0)) left
      let right ← input.denotePredicate ops B rigid expand (site.child (.operand 1)) right
      return fun current next => op.eval B (left current next) (right current next)
    | _ => none)
  | site, shape => input.denote ops B rigid [] site shape

/-- The reference meaning of a module definition, expanding at most `fuel`
nested definitions. -/
noncomputable def SpecInput.denoteDefinition (ops : DataOperations V) (B : Booleans V) (rigid : BindingId → V)
    (input : SpecInput) :
    Nat → BindingId → Option (Meaning V)
  | 0, _ => none
  | fuel + 1, id =>
    match input.definition id with
    | none => none
    | some body =>
      match Shape.ofSurface body.body with
      | none => none
      | some shape =>
        body.denotePredicate ops B rigid (input.denoteDefinition ops B rigid fuel) (body.home.child .body) shape

/-- The reference meaning of each subscript component. -/
noncomputable def Input.denoteObservation (ops : DataOperations V) (B : Booleans V) (rigid : BindingId → V)
    (input : Input) :
    List (Site × Shape) → Option (List (Meaning V))
  | [] => some []
  | (site, shape) :: rest => do
    let meaning ← input.denote ops B rigid [] site shape
    let meanings ← input.denoteObservation ops B rigid rest
    return meaning :: meanings

/-- `Init /\ [][Next]_sub` as a Core formula over flexible assignments: `init`
holds at the first state, and every step satisfies `next` or leaves each
subscript component's value unchanged. State-level meanings read both
endpoints at the same state. -/
def safety (B : Booleans V) (init next : Meaning V) (observation : List (Meaning V)) :
    Formula (BindingId → V) :=
  .conj (.state fun s => B.holds (init s s))
    (.alwaysBracket (fun s t => B.holds (next s t)) fun s => observation.map fun meaning => meaning s s)

/-- The reference meanings of `Init`, `Next` and the subscript. -/
noncomputable def SpecInput.denoteParts (ops : DataOperations V) (B : Booleans V) (rigid : BindingId → V)
    (input : SpecInput) :
    Option (Meaning V × Meaning V × List (Meaning V)) := do
  let init ← input.denoteDefinition ops B rigid input.fuel input.init
  let next ← input.denoteDefinition ops B rigid input.fuel input.next
  let observation ← input.spec.denoteObservation ops B rigid input.subscript
  return (init, next, observation)

/-- The reference safety formula of a resolved input. -/
noncomputable def SpecInput.denote (ops : DataOperations V) (B : Booleans V) (rigid : BindingId → V)
    (input : SpecInput) : Option (Formula (BindingId → V)) :=
  (input.denoteParts ops B rigid).map fun (init, next, observation) => safety B init next observation

/-- The reference safety formula of the definition `id` in a resolved registry. -/
noncomputable def denoteSpec (ops : DataOperations V) (B : Booleans V) (rigid : BindingId → V)
    (registry : CheckedRegistry) (id : BindingId) : Option (Formula (BindingId → V)) :=
  (SpecInput.ofRegistry registry id).bind (SpecInput.denote ops B rigid)

/-- A compiled predicate takes the value of a meaning at every pair of
flexible assignments and every witness assignment. -/
def PredicateEvaluates {signature : ExternalSignature} (I : DataElab.Temporal.Interpretation V signature)
    (rigid : BindingId → V) (p : DataElab.Temporal.Predicate signature) (meaning : Meaning V) : Prop :=
  ∀ current next witnesses, p.evalIn I rigid witnesses id current next = meaning current next

end Meaning

/-! ## Certified compiled formulas -/

/-- A compiled formula bound to the resolved safety input it was selected
from, with the structural check of its form against that input. -/
structure CertifiedSpec (registry : CheckedRegistry) (signature : ExternalSignature) (id : BindingId) where
  formula : DataElab.Temporal.CheckedFormula signature
  input : SpecInput
  selected : SpecInput.ofRegistry registry id = some input
  certified : input.certifies formula.form = true

/-- Check a compiled formula against the definition it was selected from. -/
def certifySpec {signature : ExternalSignature} (registry : CheckedRegistry) (id : BindingId)
    (formula : DataElab.Temporal.CheckedFormula signature) : Option (CertifiedSpec registry signature id) :=
  match selected : SpecInput.ofRegistry registry id with
  | none => none
  | some input =>
    if certified : input.certifies formula.form = true then some ⟨formula, input, selected, certified⟩
    else none

/-- Run the compiled formula lowering, then check its output. The compiled
result and its diagnostics are those of `DataElab.Temporal.lowerFormula` with
its default options; the certificate is `none` outside the admitted shape. -/
def lowerSpecCertified (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (signature : ExternalSignature) (maxDepth : Nat) (id : BindingId) :
    Except DataElab.Temporal.Diagnostic
      (DataElab.Temporal.CheckedFormula signature × Option (CertifiedSpec registry signature id)) := do
  let formula ← DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id
  return (formula, certifySpec registry id formula)

end Silmaril.Logic.Temporal.TLA.PassReference
