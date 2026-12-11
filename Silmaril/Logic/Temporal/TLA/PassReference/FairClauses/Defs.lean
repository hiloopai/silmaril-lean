module

public import Silmaril.Logic.Temporal.TLA.PassReference.Fairness.Defs

/-!
# Pass to reference for a finite conjunction of fairness clauses

This extends the one-clause fairness certificate of `PassReference.Fairness`
to the compiled temporal formula of a definition of exactly the shape

```
Fair == Safe /\ F₁ /\ … /\ Fₙ        (n ≥ 1, each Fᵢ = WF_eᵢ(Aᵢ) or SF_eᵢ(Aᵢ))
```

**Grouping.** The parser reads infix `/\` as left-associative, so the source
above is the surface tree `((Safe /\ F₁) /\ …) /\ Fₙ` (parentheses leave no
node), and `DataElab.Temporal.lowerFormula` turns each infix `/\` that
resolves to the built-in conjunction into `Form.binary .and`. The admitted
compiled form is therefore the left-nested chain
`.binary .and (… (.binary .and safe f₁) …) fₙ`. With `n = 1` this is exactly
the `Fairness` shape. Other infix groupings stay outside the shape and get no
certificate: a right-nested `Safe /\ (F₁ /\ F₂)`, `Safe` anywhere but the
leftmost conjunct, and any conjunct that is neither `Safe` nor a fairness
clause of a named action.

**Bullets.** The idiomatic bulleted list

```
Fair ==
  /\ Safe
  /\ F₁
  …
  /\ Fₙ                              (n ≥ 1)
```

is a separate shape with its own reader and check (`bulletParts`,
`certifiesBullets`, `CertifiedFairBullets`). The parser reads it as one
`Expr.junction .conjunction [Safe, F₁, …, Fₙ]`, the item at `.operand i`, and
`lowerFormula` turns it into `Form.junction .conjunction` with one compiled item
per source item, in order. Its meaning is the right-nested
`Safe ∧ (F₁ ∧ (… ∧ (Fₙ ∧ TRUE)))` (`Form.junctionFormulaIn`), so it is not
syntactically the infix chain. `Thms` proves that it holds exactly when the
infix chain of the same parts holds. Only a conjunction list whose first item
is the name `Safe` and whose every later item is a fairness clause of a named
action is admitted: `Safe` in another position, a nested list or infix
conjunction as an item, a disjunction list and a list without clauses get no
bullet certificate. The infix API keeps rejecting bullets, and the bullet API
rejects infix chains.

`Safe` is a module definition that the unchanged `SpecInput.certifies`
admits. Each `Aᵢ` is a name for a module definition, and each `eᵢ` is a
subscript of the fragment. Inline fairness actions and fairness under INSTANCE
replay (`Form.fairnessFrom`) stay outside, as in `Fairness`.

* `FairClause` is one resolved clause (kind, action, subscript sites).
  `FairClausesInput.parts` reads the chain through the reference table: each
  `/\` must resolve to the built-in conjunction, and `Safe` and every `Aᵢ` are
  read by identity. Clauses are listed in source order.
* `FairClausesInput.certifies` walks the compiled chain from the outside in,
  against the clauses in reverse. It checks each clause's kind, action
  (`SpecInput.checkDefinition`) and observation (`Input.checkObservation`)
  exactly as `FairInput.certifies` checks its one clause, and checks the
  innermost left operand with the unchanged `SpecInput.certifies`. The clause
  count, order, kinds, actions and subscripts are part of the certificate.
* The reference meaning (`fairClausesSpec`) is `safety` conjoined, left to
  right, with the Core `fairClause` of each clause. Each clause tests the
  nonstuttering `ENABLED ⟨Aᵢ⟩_eᵢ` (`fairEnabled`).
* `FairClausesInput.ofFair` reads a one-clause `FairInput` as a
  one-element list. The `Fairness` API is unchanged.
* `FairClausesInput.bulletParts` and `certifiesBullets` read and check the
  bulleted list with the same per-clause check (`certifiesClause`) and the same
  safety check. Its reference meaning is `fairBulletsSpec`, which keeps the
  trailing `TRUE` of the compiled list.

`Thms` proves that a certified compiled formula is the reference formula in
every interpretation, and that it holds exactly when the safety part and every
clause hold. The parser, the resolver, the level check, the compiled lowering
and any exporter are outside the theorem. See
`docs/projects/logic/tla-pass-reference.md#finite-fairness-conjunctions`.
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.PassReference

open Resolution DataElab

universe u

/-! ## The resolved input -/

/-- One resolved `WF_e(A)` or `SF_e(A)` clause. -/
structure FairClause where
  /-- The parsed fairness kind. -/
  kind : Surface.Fairness
  /-- The declaration the fairness body resolves to. -/
  action : BindingId
  /-- The fairness subscript components, each at its own site. -/
  subscript : List (Site × Shape)
  deriving Repr

/-- `Fair == Safe /\ F₁ /\ … /\ Fₙ` as the resolver left it. -/
structure FairClausesInput where
  /-- The selected definition. -/
  spec : Input
  /-- The declaration the leftmost conjunct resolves to. -/
  safe : BindingId
  /-- `Safe`, read by `SpecInput.ofRegistry`. -/
  safety : SpecInput
  /-- The fairness clauses, in source order. -/
  clauses : List FairClause
  deriving Repr

/-- Read a left-nested chain `((Safe /\ F₁) /\ …) /\ Fₙ` at `site`: the
identity of `Safe` and the clauses in source order. Each `/\` must resolve to
the built-in conjunction. A bare name is the chain's base, with no clauses. -/
def FairClausesInput.chain (spec : Input) : Site → Surface.Expr → Option (BindingId × List FairClause)
  | site, .ref (.operator _) [] [] => do
    let safe ← spec.target site.path
    return (safe, [])
  | site, .infix _ left (.fairness kind subscript (.ref (.operator _) [] [])) => do
    unless spec.op site.path = some (.logic .and) do none
    let fair := site.child (.operand 1)
    let action ← spec.target (fair.child (.operand 1)).path
    let subscript ← Input.subscriptAt (fair.child (.operand 0)) subscript
    let (safe, clauses) ← FairClausesInput.chain spec (site.child (.operand 0)) left
    return (safe, clauses ++ [⟨kind, action, subscript⟩])
  | _, _ => none

/-- Read `Safe /\ F₁ /\ … /\ Fₙ` from a resolved definition, with `n ≥ 1`. -/
def FairClausesInput.parts (spec : Input) : Option (BindingId × List FairClause) := do
  let (safe, clauses) ← FairClausesInput.chain spec (spec.home.child .body) spec.body
  if clauses.isEmpty then none else return (safe, clauses)

/-- The selected definition with its parts. `Safe` must be a definition of the
same module, read by `SpecInput.ofRegistry`. -/
def FairClausesInput.ofRegistry (registry : CheckedRegistry) (id : BindingId) : Option FairClausesInput := do
  let spec ← Input.ofRegistry registry id
  let (safe, clauses) ← FairClausesInput.parts spec
  let .declared home := safe | none
  unless home.moduleId = spec.home.moduleId do none
  let safety ← SpecInput.ofRegistry registry safe
  return ⟨spec, safe, safety, clauses⟩

/-- The module definitions recorded with `Safe`, read with the selected
definition's reference table: the context in which each action is checked. -/
def FairClausesInput.actions (input : FairClausesInput) : SpecInput :=
  { input.safety with spec := input.spec }

/-- A one-clause `FairInput` as a one-element clause list. -/
def FairClausesInput.ofFair (input : FairInput) : FairClausesInput :=
  ⟨input.spec, input.safe, input.safety, [⟨input.kind, input.action, input.subscript⟩]⟩

/-! ## The certificate -/

/-- Check one compiled fairness clause against a resolved clause, as
`FairInput.certifies` checks its clause. -/
def FairClausesInput.certifiesClause {signature : ExternalSignature} (input : FairClausesInput)
    (clause : FairClause) (kind : Surface.Fairness) (p : DataElab.Temporal.Predicate signature)
    (observation : DataElab.Temporal.Observation signature) : Bool :=
  sameFairness kind clause.kind &&
    input.actions.checkDefinition input.actions.fuel clause.action p &&
    input.spec.checkObservation clause.subscript observation

/-- Check a left-nested chain from the outside in, against the clauses in
reverse source order; the innermost left operand is the certified form of
`Safe`. -/
def FairClausesInput.certifiesRev {signature : ExternalSignature} (input : FairClausesInput) :
    List FairClause → DataElab.Temporal.Form signature → Bool
  | [], safe => input.safe == .declared input.safety.spec.home && input.safety.certifies safe
  | clause :: rest, .binary .and left (.fairness kind p observation) =>
    input.certifiesClause clause kind p observation && input.certifiesRev rest left
  | _ :: _, _ => false

/-- The compiled form is the certified safety form of `Safe`, conjoined left
to right with one compiled clause per resolved clause, in source order. -/
def FairClausesInput.certifies {signature : ExternalSignature} (input : FairClausesInput)
    (form : DataElab.Temporal.Form signature) : Bool :=
  input.certifiesRev input.clauses.reverse form

/-! ## The bulleted list -/

/-- Read one clause `WF_e(A)` or `SF_e(A)` of a named action at `site`. -/
def FairClausesInput.clauseAt (spec : Input) (site : Site) : Surface.Expr → Option FairClause
  | .fairness kind subscript (.ref (.operator _) [] []) => do
    let action ← spec.target (site.child (.operand 1)).path
    let subscript ← Input.subscriptAt (site.child (.operand 0)) subscript
    return ⟨kind, action, subscript⟩
  | _ => none

/-- Read the items of a bulleted list from item `index` on, each at
`.operand i` of the list's `site`. Every item must be a clause. -/
def FairClausesInput.bulletClauses (spec : Input) (site : Site) : Nat → List Surface.Expr → Option (List FairClause)
  | _, [] => some []
  | index, item :: items => do
    let clause ← FairClausesInput.clauseAt spec (site.child (.operand index)) item
    let clauses ← FairClausesInput.bulletClauses spec site (index + 1) items
    return clause :: clauses

/-- Read the bulleted `/\ Safe /\ F₁ … /\ Fₙ` from a resolved definition,
with `n ≥ 1`: a conjunction list whose first item is the name `Safe` and whose
later items are the clauses, in source order. -/
def FairClausesInput.bulletParts (spec : Input) : Option (BindingId × List FairClause) := do
  let .junction .conjunction (.ref (.operator _) [] [] :: items) := spec.body | none
  let site := spec.home.child .body
  let safe ← spec.target (site.child (.operand 0)).path
  let clauses ← FairClausesInput.bulletClauses spec site 1 items
  if clauses.isEmpty then none else return (safe, clauses)

/-- The selected bulleted definition with its parts, read as `ofRegistry`
reads the infix chain. -/
def FairClausesInput.ofRegistryBullets (registry : CheckedRegistry) (id : BindingId) : Option FairClausesInput := do
  let spec ← Input.ofRegistry registry id
  let (safe, clauses) ← FairClausesInput.bulletParts spec
  let .declared home := safe | none
  unless home.moduleId = spec.home.moduleId do none
  let safety ← SpecInput.ofRegistry registry safe
  return ⟨spec, safe, safety, clauses⟩

/-- Check compiled list items against the clauses, one to one and in order. -/
def FairClausesInput.certifiesItems {signature : ExternalSignature} (input : FairClausesInput) :
    List FairClause → List (DataElab.Temporal.Form signature) → Bool
  | [], [] => true
  | clause :: clauses, .fairness kind p observation :: items =>
    input.certifiesClause clause kind p observation && input.certifiesItems clauses items
  | _, _ => false

/-- The compiled form is a conjunction list whose first item is the certified
safety form of `Safe` and whose later items are one compiled clause per
resolved clause, in source order. -/
def FairClausesInput.certifiesBullets {signature : ExternalSignature} (input : FairClausesInput) :
    DataElab.Temporal.Form signature → Bool
  | .junction .conjunction (safe :: items) =>
    input.safe == .declared input.safety.spec.home && input.safety.certifies safe &&
      input.certifiesItems input.clauses items
  | _ => false

/-! ## Reference meaning -/

section Meaning

variable {V : Type u}

/-- The reference meaning of one clause: its kind, `A`'s meaning and the
subscript's meanings. -/
structure FairMeaning (V : Type u) where
  kind : Surface.Fairness
  action : Meaning V
  observation : List (Meaning V)

/-- The Core formula of one clause. -/
def FairMeaning.formula (B : Booleans V) (clause : FairMeaning V) : Formula (BindingId → V) :=
  fairClause B clause.kind clause.action clause.observation

/-- `base /\ F₁ /\ … /\ Fₙ`, grouped to the left as the parser groups it. -/
def fairClausesConj (B : Booleans V) (base : Formula (BindingId → V)) (clauses : List (FairMeaning V)) :
    Formula (BindingId → V) :=
  clauses.foldl (fun formula clause => .conj formula (clause.formula B)) base

/-- `Init /\ [][Next]_sub /\ F₁ /\ … /\ Fₙ` as a Core formula. -/
def fairClausesSpec (B : Booleans V) (init next : Meaning V) (observation : List (Meaning V))
    (clauses : List (FairMeaning V)) : Formula (BindingId → V) :=
  fairClausesConj B (safety B init next observation) clauses

/-- `base /\ (F₁ /\ (… /\ (Fₙ /\ TRUE)))`, as a bulleted list means it. -/
def fairBulletsConj (B : Booleans V) (base : Formula (BindingId → V)) (clauses : List (FairMeaning V)) :
    Formula (BindingId → V) :=
  .conj base (clauses.foldr (fun clause rest => .conj (clause.formula B) rest) (.state fun _ => True))

/-- The bulleted `/\ Init /\ [][Next]_sub` item followed by `F₁ … Fₙ`, as a
Core formula with the list's trailing `TRUE`. -/
def fairBulletsSpec (B : Booleans V) (init next : Meaning V) (observation : List (Meaning V))
    (clauses : List (FairMeaning V)) : Formula (BindingId → V) :=
  fairBulletsConj B (safety B init next observation) clauses

/-- The reference meanings of a list of clauses. -/
noncomputable def FairClausesInput.denoteClauses (ops : DataOperations V) (B : Booleans V)
    (rigid : BindingId → V) (input : FairClausesInput) (clauses : List FairClause) :
    Option (List (FairMeaning V)) :=
  clauses.mapM fun clause => do
    let action ← input.actions.denoteDefinition ops B rigid input.actions.fuel clause.action
    let observation ← input.spec.denoteObservation ops B rigid clause.subscript
    return ⟨clause.kind, action, observation⟩

/-- The reference meanings of `Init`, `Next`, the box subscript and every clause. -/
noncomputable def FairClausesInput.denoteParts (ops : DataOperations V) (B : Booleans V) (rigid : BindingId → V)
    (input : FairClausesInput) : Option (Meaning V × Meaning V × List (Meaning V) × List (FairMeaning V)) := do
  let (init, next, observation) ← input.safety.denoteParts ops B rigid
  let clauses ← input.denoteClauses ops B rigid input.clauses
  return (init, next, observation, clauses)

/-- The reference formula of a resolved input. -/
noncomputable def FairClausesInput.denote (ops : DataOperations V) (B : Booleans V) (rigid : BindingId → V)
    (input : FairClausesInput) : Option (Formula (BindingId → V)) :=
  (input.denoteParts ops B rigid).map fun (init, next, observation, clauses) =>
    fairClausesSpec B init next observation clauses

/-- The reference formula of the definition `id` in a resolved registry. -/
noncomputable def denoteFairClauses (ops : DataOperations V) (B : Booleans V) (rigid : BindingId → V)
    (registry : CheckedRegistry) (id : BindingId) : Option (Formula (BindingId → V)) :=
  (FairClausesInput.ofRegistry registry id).bind (FairClausesInput.denote ops B rigid)

/-- The bulleted reference formula of a resolved input. -/
noncomputable def FairClausesInput.denoteBullets (ops : DataOperations V) (B : Booleans V) (rigid : BindingId → V)
    (input : FairClausesInput) : Option (Formula (BindingId → V)) :=
  (input.denoteParts ops B rigid).map fun (init, next, observation, clauses) =>
    fairBulletsSpec B init next observation clauses

/-- The bulleted reference formula of the definition `id` in a resolved registry. -/
noncomputable def denoteFairBullets (ops : DataOperations V) (B : Booleans V) (rigid : BindingId → V)
    (registry : CheckedRegistry) (id : BindingId) : Option (Formula (BindingId → V)) :=
  (FairClausesInput.ofRegistryBullets registry id).bind (FairClausesInput.denoteBullets ops B rigid)

end Meaning

/-! ## Certified compiled formulas -/

/-- A compiled formula bound to the resolved input it was selected from, with
the structural check of its form against that input. -/
structure CertifiedFairClauses (registry : CheckedRegistry) (signature : ExternalSignature) (id : BindingId) where
  formula : DataElab.Temporal.CheckedFormula signature
  input : FairClausesInput
  selected : FairClausesInput.ofRegistry registry id = some input
  certified : input.certifies formula.form = true

/-- Check a compiled formula against the definition it was selected from. -/
def certifyFairClauses {signature : ExternalSignature} (registry : CheckedRegistry) (id : BindingId)
    (formula : DataElab.Temporal.CheckedFormula signature) :
    Option (CertifiedFairClauses registry signature id) :=
  match selected : FairClausesInput.ofRegistry registry id with
  | none => none
  | some input =>
    if certified : input.certifies formula.form = true then some ⟨formula, input, selected, certified⟩
    else none

/-- Run the compiled formula lowering, then check its output. The compiled
result and its diagnostics are those of `DataElab.Temporal.lowerFormula` with
its default options; the certificate is `none` outside the admitted shape. -/
def lowerFairClausesCertified (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (signature : ExternalSignature) (maxDepth : Nat) (id : BindingId) :
    Except DataElab.Temporal.Diagnostic
      (DataElab.Temporal.CheckedFormula signature × Option (CertifiedFairClauses registry signature id)) := do
  let formula ← DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id
  return (formula, certifyFairClauses registry id formula)

/-- A compiled bulleted formula bound to the resolved input it was selected
from, with the structural check of its form against that input. -/
structure CertifiedFairBullets (registry : CheckedRegistry) (signature : ExternalSignature) (id : BindingId) where
  formula : DataElab.Temporal.CheckedFormula signature
  input : FairClausesInput
  selected : FairClausesInput.ofRegistryBullets registry id = some input
  certified : input.certifiesBullets formula.form = true

/-- Check a compiled formula against the bulleted definition it was selected from. -/
def certifyFairBullets {signature : ExternalSignature} (registry : CheckedRegistry) (id : BindingId)
    (formula : DataElab.Temporal.CheckedFormula signature) :
    Option (CertifiedFairBullets registry signature id) :=
  match selected : FairClausesInput.ofRegistryBullets registry id with
  | none => none
  | some input =>
    if certified : input.certifiesBullets formula.form = true then some ⟨formula, input, selected, certified⟩
    else none

/-- Run the compiled formula lowering, then check its output against the
bulleted shape. The compiled result and its diagnostics are those of
`DataElab.Temporal.lowerFormula` with its default options. -/
def lowerFairBulletsCertified (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (signature : ExternalSignature) (maxDepth : Nat) (id : BindingId) :
    Except DataElab.Temporal.Diagnostic
      (DataElab.Temporal.CheckedFormula signature × Option (CertifiedFairBullets registry signature id)) := do
  let formula ← DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id
  return (formula, certifyFairBullets registry id formula)

end Silmaril.Logic.Temporal.TLA.PassReference
