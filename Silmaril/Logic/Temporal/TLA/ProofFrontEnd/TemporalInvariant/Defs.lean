module

public import Silmaril.Logic.Temporal.TLA.Surface.Defs
public import Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Semantics

/-! # Temporal invariant certificates for one structured TLA+ proof shape

TLA+ Version 2 §§7.7–8 and the TLAPS invariance pattern prove `Spec => []Inv`
for `Spec == Init /\ [][Next]_v /\ L` with two assertions and a QED:

```
<1>a. Init => Inv                  <leaf>
<1>b. Inv /\ [Next]_v => Inv'      <leaf>
<1>c. QED BY <1>a, <1>b DEF Spec
```

This opt-in profile has two layers with distinct trust.

* **Executable extraction** (`extract`, `Plan.project`): a pure function over
  the parsed `Surface.Module`. It finds the theorem, the `Spec` definition and
  the three proof items, checks that the steps name the same `Init`, `Inv`,
  `Next` and subscript variables as the statement and `Spec`, and that QED
  cites both steps and `DEF Spec`. It records each leaf (`OBVIOUS`, `BY`,
  `OMITTED`, missing or nested). It proves nothing. `Plan.project` keeps every
  original unit address and appends each step assertion as an anonymous
  proof-free theorem so the existing resolver and lowering can select it.
* **Kernel-checked transport** (`Certificate`, `Certificate.sound` in `Thms`):
  over lowered denotations, a certificate equates the lowered statement and the
  two lowered step assertions with one shared decomposition. Its fields are
  equalities checked by the kernel on the quoted lowering output. With the
  propositional reading of the two step obligations, the generic invariant rule
  gives the statement in every behavior.

Only this shape is admitted. Nested proofs, other step orders inside a step,
`ASSUME … PROVE` steps and other temporal rules are outside it; this is not
general TLAPS support. Whether a leaf proof is valid TLA+ reasoning is not
checked: each admitted leaf needs separately supplied Lean evidence. -/

namespace Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant

open Resolution DataElab DataElab.Temporal

public section

/-- The source justification of one proof item. `OBVIOUS` and `BY` leaves are
admitted: a backend would prove them, so a certificate needs supplied
evidence. `OMITTED`, a missing proof and a nested proof are unresolved here. -/
inductive Leaf where
  | obvious
  | omitted
  | byFacts (only : Bool) (facts defs : List String)
  | missing
  | structured
  deriving DecidableEq, Repr

@[expose] def Leaf.unresolved : Leaf → Bool
  | .omitted | .missing | .structured => true
  | .obvious | .byFacts .. => false

/-- One assertion step. `position` is its index in the source step list and
`unit` the appended unit that holds the assertion after `Plan.project`. -/
structure Step where
  label : String
  position : Nat
  unit : Nat
  assertion : Surface.Expr
  leaf : Leaf
  deriving Repr

/-- The source identities of one admitted invariant proof. -/
structure Plan where
  theoremUnit : Nat
  theoremName : String
  statement : Surface.Expr
  spec : String
  specUnit : Nat
  init : String
  invariant : String
  next : String
  subscript : List String
  /-- Conjuncts of `Spec` after `[][Next]_v`, such as fairness. -/
  live : Nat
  initial : Step
  preserve : Step
  qedLabel : String
  qed : Leaf
  deriving Repr

inductive Diagnostic where
  | missingTheorem (name : String)
  /-- The statement is not `S => []P` for nullary names `S` and `P`. -/
  | statementShape (unit : Nat)
  | specNotDefined (name : String)
  /-- `Spec` is not a conjunction list `Init`, `[][Next]_v`, …. -/
  | specShape (unit : Nat)
  /-- The proof is not a flat list of labelled level-1 assertions and a QED. -/
  | proofShape (unit : Nat)
  | missingInitialStep
  | missingPreservationStep
  | extraStep (label : String)
  /-- The initial step is not `Init => Inv` with the statement's names. -/
  | initialMismatch (label : String)
  /-- The preservation step is not `Inv /\ [N]_w => Inv'`. -/
  | preservationShape (label : String)
  | invariantMismatch (label : String)
  | actionMismatch (label : String) (expected found : String)
  | subscriptMismatch (label : String) (expected found : List String)
  /-- QED is not a `BY` leaf, or does not cite these steps. -/
  | qedCitation (missing : List String)
  | qedDefinition (spec : String)
  deriving Repr

section Extraction

private def nameOf : Surface.Expr → Option String
  | .ref (.operator (.ident name)) [] [] => some name
  | _ => none

private def infixOf (spellings : List String) : Surface.Expr → Option (Surface.Expr × Surface.Expr)
  | .infix (.symbol op) left right => if op ∈ spellings then some (left, right) else none
  | _ => none

private def implication := infixOf ["=>"]
private def conjunction := infixOf ["/\\", "\\land"]

/-- A subscript of variable names: `v` or `<<v₁, …, vₙ>>`. -/
private def subscriptOf : Surface.Expr → Option (List String)
  | .tuple items => items.mapM nameOf
  | e => (fun name => [name]) <$> nameOf e

/-- The recorded text of a citation `P!…!Q!T` of a theorem imported through
named INSTANCE namespaces, outermost first, as `Leaf.ofProof` writes it. -/
def instanceCitationText (path : List Surface.Ident) (name : Surface.Ident) : String :=
  "!".intercalate (path ++ [name])

private def selectedName : Surface.Selector → Option Surface.Ident
  | .named (.ident name) [] => some name
  | _ => none

private def citationText : Surface.Citation → String
  | .expr (.ref (.step ⟨.explicit level, name⟩) [] []) => s!"<{level}>{name}"
  | .expr (.ref (.operator (.ident name)) [] []) => name
  | .expr (.ref (.operator (.ident head)) [] selectors) =>
    match selectors.mapM selectedName with
    | some names@(_ :: _) => "!".intercalate (head :: names)
    | _ => "<expression>"
  | .expr _ => "<expression>"
  | .moduleName name => s!"MODULE {name}"

def Leaf.ofProof : Option Surface.Proof → Leaf
  | none => .missing
  | some .obvious => .obvious
  | some .omitted => .omitted
  | some (.byFacts only citations) =>
    .byFacts only (citations.facts.map citationText) (citations.defs.map citationText)
  | some (.steps ..) => .structured

private def specBody (units : List Surface.ModuleUnit) (before : Nat) (name : String) :
    Except Diagnostic (Nat × Surface.Expr) := do
  let matches_ := (units.take before).zipIdx.filterMap fun (unit, index) => match unit with
    | .definition (.operator .ordinary (.ident found []) body) =>
      if found = name then some (index, body) else none
    | _ => none
  let [found] := matches_ | throw (.specNotDefined name)
  return found

/-- Read the source identities of `THEOREM name == Spec => []Inv` and its
two-step proof. Purely syntactic: names are compared as written, and the
resolved lowering is compared later. -/
def extract (source : Surface.Module) (name : String) : Except Diagnostic Plan := do
  let found := source.units.zipIdx.filterMap fun (unit, index) => match unit with
    | .theoremDecl theorem_ => if theorem_.name = some name then some (index, theorem_) else none
    | _ => none
  let [(theoremUnit, theorem_)] := found | throw (.missingTheorem name)
  let .expr statement := theorem_.statement | throw (.statementShape theoremUnit)
  let some (specExpr, boxed) := implication statement | throw (.statementShape theoremUnit)
  let .prefix .always invExpr := boxed | throw (.statementShape theoremUnit)
  let (some spec, some invariant) := (nameOf specExpr, nameOf invExpr)
    | throw (.statementShape theoremUnit)
  let (specUnit, body) ← specBody source.units theoremUnit spec
  let .junction .conjunction (initExpr :: .prefix .always (.action .square nextExpr subExpr) :: live) := body
    | throw (.specShape specUnit)
  let (some init, some next, some subscript) := (nameOf initExpr, nameOf nextExpr, subscriptOf subExpr)
    | throw (.specShape specUnit)
  let some (.steps steps qedLabel qedProof) := theorem_.proof | throw (.proofShape theoremUnit)
  let ⟨.explicit 1, some qedName⟩ := qedLabel | throw (.proofShape theoremUnit)
  let mut initial : Option Step := none
  let mut preserve : Option Step := none
  for (step, position) in steps.zipIdx do
    let ⟨⟨.explicit 1, some label⟩, .assert (.expr assertion) proof⟩ := step
      | throw (.proofShape theoremUnit)
    let some (antecedent, consequent) := implication assertion | throw (.initialMismatch label)
    let entry : Step := ⟨label, position, 0, assertion, Leaf.ofProof proof⟩
    -- A step whose antecedent is a conjunction is read as the preservation step.
    match conjunction antecedent with
    | some (invBefore, .action .square stepAction stepSub) =>
      if preserve.isSome then throw (.extraStep label)
      unless nameOf invBefore = some invariant do throw (.invariantMismatch label)
      let .postfix .prime invAfter := consequent | throw (.preservationShape label)
      unless nameOf invAfter = some invariant do throw (.invariantMismatch label)
      let some action := nameOf stepAction | throw (.preservationShape label)
      unless action = next do throw (.actionMismatch label next action)
      let some found := subscriptOf stepSub | throw (.preservationShape label)
      unless found = subscript do throw (.subscriptMismatch label subscript found)
      preserve := some entry
    | some _ => throw (.preservationShape label)
    | none =>
      if initial.isSome then throw (.extraStep label)
      unless nameOf antecedent = some init ∧ nameOf consequent = some invariant do
        throw (.initialMismatch label)
      initial := some entry
  let some first := initial | throw .missingInitialStep
  let some second := preserve | throw .missingPreservationStep
  let qed := Leaf.ofProof qedProof
  let .byFacts _ facts defs := qed | throw (.qedCitation [s!"<1>{first.label}", s!"<1>{second.label}"])
  let missing := [s!"<1>{first.label}", s!"<1>{second.label}"].filter (· ∉ facts)
  unless missing.isEmpty do throw (.qedCitation missing)
  unless spec ∈ defs do throw (.qedDefinition spec)
  let base := source.units.length
  return Plan.mk theoremUnit name statement spec specUnit init invariant next subscript live.length
    { first with unit := base } { second with unit := base + 1 } qedName qed

/-- Labels of leaves this profile cannot accept as admitted. -/
def Plan.unresolved (plan : Plan) : List String :=
  [plan.initial, plan.preserve].filterMap fun step =>
    if step.leaf.unresolved then some step.label else none

/-- The labelled leaves in source order of the two steps. -/
def Plan.leaves (plan : Plan) : List (String × Leaf) :=
  (if plan.initial.position < plan.preserve.position then [plan.initial, plan.preserve]
   else [plan.preserve, plan.initial]).map fun step => (step.label, step.leaf)

/-- The source module with the theorem's proof removed and the two step
assertions appended, in that order, as anonymous proof-free theorems. Every
original unit keeps its index. -/
def Plan.project (plan : Plan) (source : Surface.Module) : Surface.Module :=
  let anonymous := fun e => Surface.ModuleUnit.theoremDecl ⟨none, .expr e, none⟩
  { source with units :=
      source.units.set plan.theoremUnit (anonymous plan.statement) ++
        [anonymous plan.initial.assertion, anonymous plan.preserve.assertion] }

end Extraction

universe u

variable {signature : ExternalSignature} {fragment : Fragment}

/-- A kernel-checked decomposition of the lowered statement and the two lowered
step assertions. The equalities say that the init step relates the statement's
initial predicate and invariant, and the preservation step its bracketed action
and observation. `primed` is the lowering of the source `Inv'`. -/
structure Decomposition (statement : Form signature fragment) (initialStep : Form signature fragment)
    (preserveStep : Predicate signature fragment) where
  init : Predicate signature fragment
  invariant : Predicate signature fragment
  next : Predicate signature fragment
  observation : Observation signature fragment
  live : List (Form signature fragment)
  primed : Predicate signature fragment
  statement_eq : statement = .binary .implies
    (.junction .conjunction (.state init :: .alwaysBracket next observation :: live))
    (.always (.state invariant))
  initial_eq : initialStep = .state (.binary .implies init invariant)
  preserve_eq : preserveStep =
    .binary .implies (.binary .and invariant (.bracket .square next observation)) primed

/-- A decomposition of a proof whose source leaves are all admitted. `OMITTED`,
missing and nested proofs make `admitted` false, so an unresolved tree has a
`Decomposition` but no `Certificate`. -/
structure Certificate (statement : Form signature fragment) (initialStep : Form signature fragment)
    (preserveStep : Predicate signature fragment) extends
    Decomposition statement initialStep preserveStep where
  leaves : List (String × Leaf)
  admitted : leaves.all (fun leaf => !leaf.2.unresolved) = true

/-- The propositional reading of the two admitted step assertions, for the
predicates of a certificate, and the transport of the lowered `Inv'` to the
invariant at the successor. These are the facts supplied evidence must give. -/
structure Obligations {V : Type u} (I : Interpretation V signature fragment) (ρ : RigidEnv V)
    (init invariant next primed : Predicate signature fragment)
    (observation : Observation signature fragment) : Prop where
  initial : ∀ s, init.toStatePred I ρ s → invariant.toStatePred I ρ s
  preserve : ∀ s t, invariant.toStatePred I ρ s →
    (next.toAction I ρ).bracket (observation.eval I ρ) s t → primed.toAction I ρ s t
  prime : ∀ s t, primed.toAction I ρ s t → invariant.toStatePred I ρ t

end

end Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant
