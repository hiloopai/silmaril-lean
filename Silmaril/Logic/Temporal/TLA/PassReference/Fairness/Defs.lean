module

public import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Defs

/-!
# Pass to reference for one fairness conjunct

This extends the safety certificate of `PassReference.Spec.Defs` to the
compiled temporal formula of a definition of exactly the shape

```
Fair == Safe /\ WF_e(A)        or        Fair == Safe /\ SF_e(A)
```

where `Safe` names a module definition `Init /\ [][Next]_sub` that the safety
certificate admits, `A` names a module definition and `e` is a subscript of the
fragment, as `DataElab.Temporal.lowerFormula` produces it. Nothing else is
admitted: no second fairness conjunct, no fairness of an inline action, no
`Safe` outside the selected module, no fairness under INSTANCE replay
(`Form.fairnessFrom`).

* `FairInput` is the resolved input. `FairInput.ofRegistry` reads the selected
  definition with `Input.ofRegistry` and, through the resolver's reference
  table, the identities of `Safe` and `A`, the resolved `\land`, and the
  subscript components at their sites (`FairInput.parts`). `Safe` is read with
  the unchanged `SpecInput.ofRegistry`. `A` is checked against the module
  definitions `SpecInput.moduleDefinitions` recorded there, read with the
  selected definition's reference table (`FairInput.actions`).
* `FairInput.certifies` accepts exactly a compiled form
  `.binary .and safe (.fairness kind p obs)` where `safe` passes the unchanged
  `SpecInput.certifies`, `kind` is the parsed kind, `p` passes
  `SpecInput.checkDefinition` against `A`, and `obs` passes
  `Input.checkObservation` against the fairness subscript.
* The reference meaning (`fairSpec`) is `safety` conjoined with the Core
  `Formula.weakFair` or `Formula.strongFair` of `A`'s meaning and the
  subscript's meanings. Both Core operators test the enabledness of the
  nonstuttering `⟨A⟩_e`, not of `A`: `fairEnabled` names that test.
* `CertifiedFair` packages a compiled formula with the selected input and the
  check; `lowerFairCertified` runs the unchanged compiled `lowerFormula`, then
  the check.

`Thms` proves that a certified compiled formula is the reference formula in
every interpretation and spells out its satisfaction. The parser, the
resolver, the level check, the compiled lowering and any exporter are outside
the theorem. See `docs/projects/logic/tla-pass-reference.md#fairness-conjuncts`.
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.PassReference

open Resolution DataElab

universe u

/-! ## The resolved input -/

/-- `Fair == Safe /\ WF_e(A)` (or `SF_e(A)`) as the resolver left it. -/
structure FairInput where
  /-- The selected definition. -/
  spec : Input
  /-- The declaration the left conjunct resolves to. -/
  safe : BindingId
  /-- `Safe`, read by `SpecInput.ofRegistry`. -/
  safety : SpecInput
  /-- The parsed fairness kind. -/
  kind : Surface.Fairness
  /-- The declaration the fairness body resolves to. -/
  action : BindingId
  /-- The fairness subscript components, each at its own site in `spec`. -/
  subscript : List (Site × Shape)
  deriving Repr

/-- Read a subscript: a tuple, whose components sit at `.operand i`, or a
single expression. -/
def Input.subscriptAt (observed : Site) : Surface.Expr → Option (List (Site × Shape))
  | .tuple items => items.zipIdx.mapM fun (item, index) =>
      (Shape.ofSurface item).map fun shape => (observed.child (.operand index), shape)
  | expr => (Shape.ofSurface expr).map fun shape => [(observed, shape)]

/-- Read `Safe /\ WF_e(A)` from a resolved definition. `Safe` and `A` are
names; `/\` must resolve to the built-in conjunction. In `WF_e(A)` the
subscript sits at `.operand 0` and the action at `.operand 1`. -/
def FairInput.parts (spec : Input) :
    Option (BindingId × Surface.Fairness × BindingId × List (Site × Shape)) := do
  let .infix _ (.ref (.operator _) [] []) (.fairness kind subscript (.ref (.operator _) [] [])) :=
    spec.body | none
  let site := spec.home.child .body
  unless spec.op site.path = some (.logic .and) do none
  let safe ← spec.target (site.child (.operand 0)).path
  let fair := site.child (.operand 1)
  let action ← spec.target (fair.child (.operand 1)).path
  let subscript ← Input.subscriptAt (fair.child (.operand 0)) subscript
  return (safe, kind, action, subscript)

/-- The selected definition with its parts. `Safe` must be a definition of the
same module, read by `SpecInput.ofRegistry`. -/
def FairInput.ofRegistry (registry : CheckedRegistry) (id : BindingId) : Option FairInput := do
  let spec ← Input.ofRegistry registry id
  let (safe, kind, action, subscript) ← FairInput.parts spec
  let .declared home := safe | none
  unless home.moduleId = spec.home.moduleId do none
  let safety ← SpecInput.ofRegistry registry safe
  return ⟨spec, safe, safety, kind, action, subscript⟩

/-- The module definitions recorded with `Safe`, read with the selected
definition's reference table: the context in which `A` is checked. -/
def FairInput.actions (input : FairInput) : SpecInput :=
  { input.safety with spec := input.spec }

/-! ## The certificate -/

/-- Equality of fairness kinds. -/
def sameFairness : Surface.Fairness → Surface.Fairness → Bool
  | .weak, .weak | .strong, .strong => true
  | _, _ => false

/-- The compiled form is the certified safety form of `Safe`, conjoined with
`WF_e(A)` or `SF_e(A)` of the parsed kind, whose action certifies against `A`
and whose observation certifies component by component against `e`. -/
def FairInput.certifies {signature : ExternalSignature} (input : FairInput) :
    DataElab.Temporal.Form signature → Bool
  | .binary .and safe (.fairness kind p observation) =>
    input.safe == .declared input.safety.spec.home && sameFairness kind input.kind &&
      input.safety.certifies safe &&
      input.actions.checkDefinition input.actions.fuel input.action p &&
      input.spec.checkObservation input.subscript observation
  | _ => false

/-! ## Reference meaning -/

section Meaning

variable {V : Type u}

/-- The values of a subscript's components at one state. -/
def subscriptValue (observation : List (Meaning V)) (s : BindingId → V) : List V :=
  observation.map fun meaning => meaning s s

/-- A `⟨A⟩_e` step: an `A` step that changes the value of the subscript. -/
def fairStep (B : Booleans V) (action : Meaning V) (observation : List (Meaning V))
    (s t : BindingId → V) : Prop :=
  B.holds (action s t) ∧ subscriptValue observation t ≠ subscriptValue observation s

/-- `ENABLED ⟨A⟩_e`: some successor valuation is a `⟨A⟩_e` step. A successor
that keeps the subscript does not count. -/
def fairEnabled (B : Booleans V) (action : Meaning V) (observation : List (Meaning V))
    (s : BindingId → V) : Prop :=
  ∃ t, fairStep B action observation s t

/-- The premise of a fairness kind on a test along a behavior: `WF` needs the
test to hold from some point on, `SF` to hold infinitely often. -/
def fairPremise (kind : Surface.Fairness) (enabled : Nat → Prop) : Prop :=
  match kind with
  | .weak => ∃ i, ∀ j, i ≤ j → enabled j
  | .strong => ∀ i, ∃ j, i ≤ j ∧ enabled j

/-- `WF_e(A)` or `SF_e(A)` as a Core formula over flexible assignments. -/
def fairClause (B : Booleans V) (kind : Surface.Fairness) (action : Meaning V)
    (observation : List (Meaning V)) : Formula (BindingId → V) :=
  match kind with
  | .weak => .weakFair (fun s t => B.holds (action s t)) (subscriptValue observation)
  | .strong => .strongFair (fun s t => B.holds (action s t)) (subscriptValue observation)

/-- `Init /\ [][Next]_sub /\ WF_e(A)` (or `SF_e(A)`) as a Core formula. -/
def fairSpec (B : Booleans V) (kind : Surface.Fairness) (init next : Meaning V)
    (observation : List (Meaning V)) (action : Meaning V) (fairObservation : List (Meaning V)) :
    Formula (BindingId → V) :=
  .conj (safety B init next observation) (fairClause B kind action fairObservation)

/-- The reference meanings of `Init`, `Next`, the box subscript, `A` and the
fairness subscript. -/
noncomputable def FairInput.denoteParts (ops : DataOperations V) (B : Booleans V) (rigid : BindingId → V)
    (input : FairInput) :
    Option (Meaning V × Meaning V × List (Meaning V) × Meaning V × List (Meaning V)) := do
  let (init, next, observation) ← input.safety.denoteParts ops B rigid
  let action ← input.actions.denoteDefinition ops B rigid input.actions.fuel input.action
  let fairObservation ← input.spec.denoteObservation ops B rigid input.subscript
  return (init, next, observation, action, fairObservation)

/-- The reference formula of a resolved input. -/
noncomputable def FairInput.denote (ops : DataOperations V) (B : Booleans V) (rigid : BindingId → V)
    (input : FairInput) : Option (Formula (BindingId → V)) :=
  (input.denoteParts ops B rigid).map fun (init, next, observation, action, fairObservation) =>
    fairSpec B input.kind init next observation action fairObservation

/-- The reference formula of the definition `id` in a resolved registry. -/
noncomputable def denoteFair (ops : DataOperations V) (B : Booleans V) (rigid : BindingId → V)
    (registry : CheckedRegistry) (id : BindingId) : Option (Formula (BindingId → V)) :=
  (FairInput.ofRegistry registry id).bind (FairInput.denote ops B rigid)

end Meaning

/-! ## Certified compiled formulas -/

/-- A compiled formula bound to the resolved input it was selected from, with
the structural check of its form against that input. -/
structure CertifiedFair (registry : CheckedRegistry) (signature : ExternalSignature) (id : BindingId) where
  formula : DataElab.Temporal.CheckedFormula signature
  input : FairInput
  selected : FairInput.ofRegistry registry id = some input
  certified : input.certifies formula.form = true

/-- Check a compiled formula against the definition it was selected from. -/
def certifyFair {signature : ExternalSignature} (registry : CheckedRegistry) (id : BindingId)
    (formula : DataElab.Temporal.CheckedFormula signature) : Option (CertifiedFair registry signature id) :=
  match selected : FairInput.ofRegistry registry id with
  | none => none
  | some input =>
    if certified : input.certifies formula.form = true then some ⟨formula, input, selected, certified⟩
    else none

/-- Run the compiled formula lowering, then check its output. The compiled
result and its diagnostics are those of `DataElab.Temporal.lowerFormula` with
its default options; the certificate is `none` outside the admitted shape. -/
def lowerFairCertified (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (signature : ExternalSignature) (maxDepth : Nat) (id : BindingId) :
    Except DataElab.Temporal.Diagnostic
      (DataElab.Temporal.CheckedFormula signature × Option (CertifiedFair registry signature id)) := do
  let formula ← DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id
  return (formula, certifyFair registry id formula)

end Silmaril.Logic.Temporal.TLA.PassReference
