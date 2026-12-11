module

public import Silmaril.Logic.Temporal.TLA.PassReference.SpecApply.Defs
public import Silmaril.Logic.Temporal.TLA.PassReference.FairApply.Defs

/-!
# Pass to reference for one native specification with call operands and fairness

This certifies a single definition that states the whole specification:

```
Spec == Init /\ [][Next]_sub /\ F₁ /\ … /\ Fₖ          (k ≥ 1)

Spec ==
  /\ Init
  /\ [][Next]_sub
  /\ F₁
  …
  /\ Fₖ
```

where `Init` and `Next` are each a name or a direct first-order call, as in
`SpecCallInput` (`Start(0, 0) /\ [][Step(0, 1)]_<<x, y>>`), and each `Fᵢ` is
`WF_eᵢ(Aᵢ)` or `SF_eᵢ(Aᵢ)` with `Aᵢ` a name or a direct first-order call, as
in `FairApplyInput`. Unlike `FairApplyInput`, the safety part is not a name of
another definition: it is written inline, in the same definition.

* **Grouping.** The infix form parses left-nested,
  `((Init /\ [][Next]_sub) /\ F₁) /\ … /\ Fₖ`; its innermost conjunction is
  read by `SpecCallInput.partsAt`, the reader of `SpecCallInput.parts` at a
  site (`Thms` proves that `parts` is `partsAt` of the body). The bulleted list
  is one conjunction list `[Init, [][Next]_sub, F₁, …, Fₖ]`: its first two
  items sit at the sites `.operand 0` and `.operand 1` of the list, the sites
  at which the infix reader reads `Init` and the box, so both read them with
  `SpecCallInput.operandsAt`.
* **The safety part.** It is a `SpecCallInput` whose operands and subscript
  sit at their sites in the selected definition, and is checked by the
  unchanged `SpecCallInput.certifies`: a name by `SpecApplyInput.checkDefinition`,
  a call by `CallScope.checkCall` in the selected definition's scope
  (`SpecCallInput.scope`), and a call as `Init` only with a state-level callee
  (`CallScope.stateCallee`). The bulleted check passes the list's first two
  compiled items to it as the conjunction they mean.
* **The clauses.** They are read by `FairApplyInput.clauseAt` and checked by
  the unchanged `FairApplyInput.certifiesClause` of `SpecCallFairInput.fair`:
  the same selected definition, the same module definitions and the same
  `CallScope` as the safety part. The infix walk is that of
  `FairApplyInput.certifiesRev` with the safety check at the base; the bulleted
  walk is `FairApplyInput.certifiesItems`.
* **Meaning.** The reference formula of the infix form is the unchanged
  `fairClausesSpec` of the `SpecCallInput.denoteParts` meanings and the
  `FairApplyInput.denoteClauses` meanings. That of the bulleted list is
  `callBulletsSpec`: the state conjunct, then `fairBulletsConj` over the box,
  as the list compiles; `Thms` proves it holds on the same behaviors.

The admitted calls are those of `CallScope`: same-module, exact-arity,
first-order callees whose bodies are in the action fragment (so they call
nothing and are not recursive), with state-level actuals. Higher-order calls,
INSTANCE, the parser, the resolver, the level check, the compiled lowering and
any exporter are outside the theorems. See
`docs/projects/logic/tla-pass-reference.md#one-specification-with-call-operands-and-fairness`.
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.PassReference

open Resolution DataElab

universe u

/-! ## Reading the safety part at a site -/

/-- The resolved operands of `Init /\ [][Next]_sub`: `Init`, `Next` and the
subscript components with their sites. -/
abbrev SpecCallParts := FairApplyAction × FairApplyAction × List (Site × Shape)

/-- Read `Init` at `.operand 0` of `site` and `[][Next]_sub` at `.operand 1`,
as `SpecCallInput.parts` reads them: `[]` resolved to the built-in, each
operand by `FairApplyInput.actionAt` and the subscript by `Input.subscriptAt`. -/
def SpecCallInput.operandsAt (spec : Input) (site : Site) (init : Surface.Expr) :
    Surface.Expr → Option SpecCallParts
  | .prefix .always (.action .square next subscript) => do
    let box := site.child (.operand 1)
    unless spec.target box.path = some (.builtin (.symbol .prefix "[]")) do none
    let init ← FairApplyInput.actionAt spec (site.child (.operand 0)) init
    let bracket := box.child (.operand 0)
    let next ← FairApplyInput.actionAt spec (bracket.child (.operand 0)) next
    let subscript ← Input.subscriptAt (bracket.child (.operand 1)) subscript
    return (init, next, subscript)
  | _ => none

/-- Read `Init /\ [][Next]_sub` at `site`, with `/\` resolved to the built-in
conjunction. `SpecCallInput.parts` is this at the body. -/
def SpecCallInput.partsAt (spec : Input) (site : Site) : Surface.Expr → Option SpecCallParts
  | .infix _ init box => do
    unless spec.op site.path = some (.logic .and) do none
    SpecCallInput.operandsAt spec site init box
  | _ => none

/-! ## The resolved input -/

/-- Read a left-nested chain `((Init /\ [][Next]_sub) /\ F₁) /\ … /\ Fₖ` at
`site`: the innermost conjunction by `SpecCallInput.partsAt`, each clause by
`FairApplyInput.clauseAt`. -/
def SpecCallFairInput.chain (spec : Input) : Site → Surface.Expr → Option (SpecCallParts × List FairApplyClause)
  | site, expr@(.infix _ left right) =>
    match SpecCallInput.partsAt spec site expr with
    | some parts => some (parts, [])
    | none => do
      unless spec.op site.path = some (.logic .and) do none
      let clause ← FairApplyInput.clauseAt spec (site.child (.operand 1)) right
      let (parts, clauses) ← SpecCallFairInput.chain spec (site.child (.operand 0)) left
      return (parts, clauses ++ [clause])
  | _, _ => none

/-- Read the infix `Init /\ [][Next]_sub /\ F₁ /\ … /\ Fₖ`, with `k ≥ 1`. -/
def SpecCallFairInput.parts (spec : Input) : Option (SpecCallParts × List FairApplyClause) := do
  let (parts, clauses) ← SpecCallFairInput.chain spec (spec.home.child .body) spec.body
  if clauses.isEmpty then none else return (parts, clauses)

/-- Read the bulleted `/\ Init /\ [][Next]_sub /\ F₁ … /\ Fₖ`, with `k ≥ 1`:
`Init` and the box at items 0 and 1, clause `i` at item `i + 1`. -/
def SpecCallFairInput.bulletParts (spec : Input) : Option (SpecCallParts × List FairApplyClause) := do
  let .junction .conjunction (init :: box :: items) := spec.body | none
  let site := spec.home.child .body
  let parts ← SpecCallInput.operandsAt spec site init box
  let clauses ← FairApplyInput.bulletClauses spec site 2 items
  if clauses.isEmpty then none else return (parts, clauses)

/-- One definition `Init /\ [][Next]_sub /\ F₁ /\ … /\ Fₖ` (infix or
bulleted) with call operands, as the resolver left it. -/
structure SpecCallFairInput where
  /-- The safety part: the selected definition, `Init`, `Next`, the box
  subscript at their sites in it, and the module's definitions. -/
  safety : SpecCallInput
  /-- The clauses, in source order. -/
  clauses : List FairApplyClause
  deriving Repr

/-- Complete parts read from the selected definition, with its module's
nullary and first-order definitions. -/
def SpecCallFairInput.ofParts (registry : CheckedRegistry) (spec : Input) :
    Option (SpecCallParts × List FairApplyClause) → Option SpecCallFairInput
  | none => none
  | some ((init, next, subscript), clauses) =>
    some ⟨⟨spec, init, next, subscript, SpecInput.moduleDefinitions registry spec.home.moduleId,
      FairApplyInput.moduleCallees registry spec.home.moduleId⟩, clauses⟩

/-- The selected infix definition with its parts. -/
def SpecCallFairInput.ofRegistry (registry : CheckedRegistry) (id : BindingId) : Option SpecCallFairInput := do
  let spec ← Input.ofRegistry registry id
  SpecCallFairInput.ofParts registry spec (SpecCallFairInput.parts spec)

/-- The selected bulleted definition with its parts. -/
def SpecCallFairInput.ofRegistryBullets (registry : CheckedRegistry) (id : BindingId) :
    Option SpecCallFairInput := do
  let spec ← Input.ofRegistry registry id
  SpecCallFairInput.ofParts registry spec (SpecCallFairInput.bulletParts spec)

/-- The clauses' context, as `FairApplyInput` checks and denotes clauses: the
selected definition, the module's definitions (for a named action, through
`FairApplyInput.actions`) and the module's callees (for a call, through
`FairApplyInput.calls`, the safety part's `CallScope`). Its `safe` is the
selected definition itself; no `FairApplyInput` check of `Safe` is used. -/
def SpecCallFairInput.fair (input : SpecCallFairInput) : FairApplyInput :=
  ⟨input.safety.spec, .declared input.safety.spec.home, input.safety.bodies.safety, input.clauses,
    input.safety.callees⟩

/-! ## The certificate -/

section Check

variable {signature : ExternalSignature}

/-- Check a left-nested chain from the outside in, against the clauses in
reverse source order: each clause by `FairApplyInput.certifiesClause`, the
innermost left operand by `SpecCallInput.certifies`. -/
def SpecCallFairInput.certifiesRev (input : SpecCallFairInput) :
    List FairApplyClause → DataElab.Temporal.Form signature → Bool
  | [], safety => input.safety.certifies safety
  | clause :: rest, .binary .and left (.fairness kind p observation) =>
    input.fair.certifiesClause clause kind p observation && input.certifiesRev rest left
  | _ :: _, _ => false

/-- The compiled infix form: the certified safety form, conjoined left to
right with one compiled clause per resolved clause. -/
def SpecCallFairInput.certifies (input : SpecCallFairInput) (form : DataElab.Temporal.Form signature) : Bool :=
  input.certifiesRev input.clauses.reverse form

/-- The compiled bulleted form: a conjunction list whose first two items,
as the conjunction they mean, pass `SpecCallInput.certifies`, followed by one
compiled clause per resolved clause (`FairApplyInput.certifiesItems`). -/
def SpecCallFairInput.certifiesBullets (input : SpecCallFairInput) : DataElab.Temporal.Form signature → Bool
  | .junction .conjunction (init :: box :: items) =>
    input.safety.certifies (.binary .and init box) && input.fair.certifiesItems input.clauses items
  | _ => false

end Check

/-! ## Reference meaning -/

section Meaning

variable {V : Type u}

/-- The bulleted `/\ Init /\ [][Next]_sub /\ F₁ … /\ Fₙ` as a Core formula:
the state conjunct, then the box conjoined with the clauses to the right and
the list's trailing `TRUE` (`fairBulletsConj`). -/
def callBulletsSpec (B : Booleans V) (init next : Meaning V) (observation : List (Meaning V))
    (clauses : List (FairMeaning V)) : Formula (BindingId → V) :=
  .conj (.state fun s => B.holds (init s s))
    (fairBulletsConj B
      (.alwaysBracket (fun s t => B.holds (next s t)) fun s => observation.map fun meaning => meaning s s) clauses)

variable (ops : DataOperations V) (B : Booleans V) (rigid : BindingId → V)

/-- The reference meanings of `Init`, `Next`, the box subscript
(`SpecCallInput.denoteParts`) and every clause (`FairApplyInput.denoteClauses`). -/
noncomputable def SpecCallFairInput.denoteParts (input : SpecCallFairInput) :
    Option (Meaning V × Meaning V × List (Meaning V) × List (FairMeaning V)) := do
  let (init, next, observation) ← input.safety.denoteParts ops B rigid
  let clauses ← input.fair.denoteClauses ops B rigid input.clauses
  return (init, next, observation, clauses)

/-- The infix reference formula of a resolved input. -/
noncomputable def SpecCallFairInput.denote (input : SpecCallFairInput) : Option (Formula (BindingId → V)) :=
  (input.denoteParts ops B rigid).map fun (init, next, observation, clauses) =>
    fairClausesSpec B init next observation clauses

/-- The bulleted reference formula of a resolved input. -/
noncomputable def SpecCallFairInput.denoteBullets (input : SpecCallFairInput) :
    Option (Formula (BindingId → V)) :=
  (input.denoteParts ops B rigid).map fun (init, next, observation, clauses) =>
    callBulletsSpec B init next observation clauses

/-- The infix reference formula of the definition `id` in a resolved registry. -/
noncomputable def denoteSpecCallFair (registry : CheckedRegistry) (id : BindingId) :
    Option (Formula (BindingId → V)) :=
  (SpecCallFairInput.ofRegistry registry id).bind (SpecCallFairInput.denote ops B rigid)

/-- The bulleted reference formula of the definition `id` in a resolved registry. -/
noncomputable def denoteSpecCallFairBullets (registry : CheckedRegistry) (id : BindingId) :
    Option (Formula (BindingId → V)) :=
  (SpecCallFairInput.ofRegistryBullets registry id).bind (SpecCallFairInput.denoteBullets ops B rigid)

end Meaning

/-! ## Certified compiled formulas -/

/-- A compiled infix formula bound to the resolved input it was selected
from, with the structural check of its form against that input. -/
structure CertifiedSpecCallFair (registry : CheckedRegistry) (signature : ExternalSignature) (id : BindingId) where
  formula : DataElab.Temporal.CheckedFormula signature
  input : SpecCallFairInput
  selected : SpecCallFairInput.ofRegistry registry id = some input
  certified : input.certifies formula.form = true

/-- Check a compiled formula against the infix definition it was selected from. -/
def certifySpecCallFair {signature : ExternalSignature} (registry : CheckedRegistry) (id : BindingId)
    (formula : DataElab.Temporal.CheckedFormula signature) : Option (CertifiedSpecCallFair registry signature id) :=
  match selected : SpecCallFairInput.ofRegistry registry id with
  | none => none
  | some input =>
    if certified : input.certifies formula.form = true then some ⟨formula, input, selected, certified⟩
    else none

/-- Run the compiled formula lowering, then check its output. The compiled
result and its diagnostics are those of `DataElab.Temporal.lowerFormula`. -/
def lowerSpecCallFairCertified (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (signature : ExternalSignature) (maxDepth : Nat) (id : BindingId) :
    Except DataElab.Temporal.Diagnostic
      (DataElab.Temporal.CheckedFormula signature × Option (CertifiedSpecCallFair registry signature id)) := do
  let formula ← DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id
  return (formula, certifySpecCallFair registry id formula)

/-- A compiled bulleted formula bound to the resolved input it was selected
from, with the structural check of its form against that input. -/
structure CertifiedSpecCallFairBullets (registry : CheckedRegistry) (signature : ExternalSignature)
    (id : BindingId) where
  formula : DataElab.Temporal.CheckedFormula signature
  input : SpecCallFairInput
  selected : SpecCallFairInput.ofRegistryBullets registry id = some input
  certified : input.certifiesBullets formula.form = true

/-- Check a compiled formula against the bulleted definition it was selected from. -/
def certifySpecCallFairBullets {signature : ExternalSignature} (registry : CheckedRegistry) (id : BindingId)
    (formula : DataElab.Temporal.CheckedFormula signature) :
    Option (CertifiedSpecCallFairBullets registry signature id) :=
  match selected : SpecCallFairInput.ofRegistryBullets registry id with
  | none => none
  | some input =>
    if certified : input.certifiesBullets formula.form = true then some ⟨formula, input, selected, certified⟩
    else none

/-- Run the compiled formula lowering, then check its output against the
bulleted shape. -/
def lowerSpecCallFairBulletsCertified (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (signature : ExternalSignature) (maxDepth : Nat) (id : BindingId) :
    Except DataElab.Temporal.Diagnostic
      (DataElab.Temporal.CheckedFormula signature × Option (CertifiedSpecCallFairBullets registry signature id)) := do
  let formula ← DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id
  return (formula, certifySpecCallFairBullets registry id formula)

end Silmaril.Logic.Temporal.TLA.PassReference
