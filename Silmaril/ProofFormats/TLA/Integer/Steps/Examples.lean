module

public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Thms
public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Profile.Defs
public import Silmaril.ProofFormats.TLA.Integer.Profile.Examples
import Silmaril.Logic.LinArith.Integer.Thms
import Silmaril.Logic.SAT.LRAT.Thms
import Lean
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
public meta import Silmaril.ProofFormats.TLA.Integer.Examples
public meta import Silmaril.ProofFormats.TLA.Integer.Leaf.Examples
public meta import Silmaril.Logic.Temporal.TLA.Smt.Integer.Profile.Defs
public meta import Lean

/-! # A structured proof of `ScopedGap` through the shared proof front end

The theorem `Gap` of `Integer.Leaf.Examples`, with a two-step proof in place of its leaf:

```
<1>1. x + 1 <= y \/ flag
  BY ONLY Gap!Lower
<1> QED BY ONLY <1>1, Gap!Upper, Width, Small
```

`ProofFrontEnd.prepareProofWith` resolves it under the integer `LoweringProfile`
(`Profile.prepareProof`): the pinned `EXTENDS Integers`, the theorem's `NEW` declarations as
declaration domains, the step's formula lowered by the profile, and each leaf's citations
and usable facts by the front end's `Names`, `Scope` and `resolveLeaf`. `<1>1` is in scope
at `QED` and not in its own proof. The result is quoted (`resolved`). The kernel then

* converts it to a `Steps.Proof` and checks every leaf's selection against the shared
  `LeafScope.usableFacts` rule over that leaf's own scope (`Profile.toProof`). The step
  leaf's scope is the theorem's context; the `QED` leaf's scope adds `<1>1` with
  `Origin.step 1 "1"`;
* types, encodes and certifies each leaf from its usable facts alone (`stepCertificate`,
  `qedCertificate`). The step leaf types only `x`, `y` and `flag`, and its lemma
  `x < y ⇒ x + 1 ≤ y` needs integrality. The `QED` leaf uses `<1>1` as a fact, and its lemma
  is the integral gap;
* proves the theorem by the cut rule `Steps.Proof.valid_of_leaves`, which requires both
  leaves (`gap`). It is the theorem of `Integer.Leaf.Examples` (`same_statement`).

Controls: the step is never assumed. `QED` without `<1>1` loses the fact, and the
certificate cannot be bound to it. `<1>2` is not in scope. An `OMITTED`, `OBVIOUS` or missing
step proof is refused, not assumed. A changed step formula changes both leaves, and neither
certificate is bound to them. A nested `<2>1`, and the step inside its own proof, are out of
scope. A `USE` inside the step's proof does not reach `QED`. Other steps are refused, and
`prepareLeafWith`, `prepare` and the leaf proof are unchanged.
-/

namespace Silmaril.ProofFormats.TLA.Integer.Steps.Examples

open Silmaril.Logic.Temporal.TLA
open Smt.Integer Smt.Integer.Leaf DataElab DataElab.Tagged Resolution
open ProofFrontEnd (FactRef StepName ProfiledFact ProfiledProof ProfiledTheorem
  ProfileDiagnostic Diagnostic)
open LeafScope (Origin Citation)
open Silmaril.Logic.Smt.DPLLT (Arith.Certificate Arith.checkClause Clause)
open Silmaril.Logic.SAT (CNF LRAT.Step LRAT.check)

universe u

meta section

open Lean

/-- The structured proof of `Gap`. -/
public def structured : String :=
  "<1>1. x + 1 <= y \\/ flag\n  BY ONLY Gap!Lower\n<1> QED BY ONLY <1>1, Gap!Upper, Width, Small"

def quoteOrigin : Origin → Expr
  | .domain => mkConst ``LeafScope.Origin.domain
  | .hypothesis label => mkApp (mkConst ``LeafScope.Origin.hypothesis) (toExpr label)
  | .assumption name => mkApp (mkConst ``LeafScope.Origin.assumption) (toExpr name)
  | .step level label => mkApp2 (mkConst ``LeafScope.Origin.step) (toExpr level) (toExpr label)
  | .sufficient => mkConst ``LeafScope.Origin.sufficient
  | .assumed => mkConst ``LeafScope.Origin.assumed
  | .condition level label =>
    mkApp2 (mkConst ``LeafScope.Origin.condition) (toExpr level) (toExpr label)
  | .branch level label => mkApp2 (mkConst ``LeafScope.Origin.branch) (toExpr level) (toExpr label)
  | .antecedent => mkConst ``LeafScope.Origin.antecedent
  | .had => mkConst ``LeafScope.Origin.had
  | .namedHad level label =>
    mkApp2 (mkConst ``LeafScope.Origin.namedHad) (toExpr level) (toExpr label)
  | .namedSufficient level label =>
    mkApp2 (mkConst ``LeafScope.Origin.namedSufficient) (toExpr level) (toExpr label)

def termType : Expr := mkConst ``Smt.Integer.Term

def quoteStepName (name : StepName) : Expr :=
  mkApp2 (mkConst ``StepName.mk) (toExpr name.level) (toExpr name.label)

def quoteFactRef : FactRef → Expr
  | .assumption unit => mkApp (mkConst ``FactRef.assumption) (toExpr unit)
  | .hypothesis label => mkApp (mkConst ``FactRef.hypothesis) (toExpr label)
  | .theoremDecl unit => mkApp (mkConst ``FactRef.theoremDecl) (toExpr unit)
  | .step name => mkApp (mkConst ``FactRef.step) (quoteStepName name)
  | .domain unit => mkApp (mkConst ``FactRef.domain) (toExpr unit)
  | .sufficient unit => mkApp (mkConst ``FactRef.sufficient) (toExpr unit)
  | .assumed unit => mkApp (mkConst ``FactRef.assumed) (toExpr unit)
  | .component unit => mkApp (mkConst ``FactRef.component) (toExpr unit)
  | .caseCondition unit => mkApp (mkConst ``FactRef.caseCondition) (toExpr unit)
  | .branch unit => mkApp (mkConst ``FactRef.branch) (toExpr unit)
  | .antecedent unit => mkApp (mkConst ``FactRef.antecedent) (toExpr unit)
  | .had unit => mkApp (mkConst ``FactRef.had) (toExpr unit)
  | fact => panic! s!"unexpected fact {reprStr fact}"

def quoteRef : Option FactRef → Expr
  | some ref => mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``FactRef) (quoteFactRef ref)
  | none => mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``FactRef)

def quoteFactRefs (facts : List FactRef) : MetaM Expr :=
  Meta.mkListLit (mkConst ``FactRef) (facts.map quoteFactRef)

def quoteStatus : ProofFrontEnd.Unresolved → MetaM Expr
  | .missing => return mkConst ``ProofFrontEnd.Unresolved.missing
  | .omitted => return mkConst ``ProofFrontEnd.Unresolved.omitted
  | .obvious => return mkConst ``ProofFrontEnd.Unresolved.obvious
  | .byFacts only facts defs => do
    return mkApp3 (mkConst ``ProofFrontEnd.Unresolved.byFacts) (toExpr only)
      (← quoteFactRefs facts) (toExpr defs)

partial def quoteProof : ProfiledProof Smt.Integer.Term → Elab.Term.TermElabM Expr
  | .leaf status usable => do
    return mkApp3 (mkConst ``ProfiledProof.leaf) termType (← quoteStatus status)
      (← quoteFactRefs usable)
  | .step name formula proof rest => do
    return mkApp5 (mkConst ``ProfiledProof.step) termType (quoteStepName name)
      (← Integer.Examples.quoteTerm formula) (← quoteProof proof) (← quoteProof rest)
  | .sufficesFormula unit formula justification rest => do
    return mkApp5 (mkConst ``ProfiledProof.sufficesFormula) termType (toExpr unit)
      (← Integer.Examples.quoteTerm formula) (← quoteProof justification) (← quoteProof rest)
  | .sufficesSequent unit premise conclusion justification rest => do
    return mkApp6 (mkConst ``ProfiledProof.sufficesSequent) termType (toExpr unit)
      (← Integer.Examples.quoteTerm premise) (← Integer.Examples.quoteTerm conclusion)
      (← quoteProof justification) (← quoteProof rest)
  | .sufficesComponents unit premises conclusion justification rest => do
    let pairType := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Nat) termType
    let premises ← premises.mapM fun (key, premise) => do
      return mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkConst ``Nat) termType
        (toExpr key) (← Integer.Examples.quoteTerm premise)
    return mkApp6 (mkConst ``ProfiledProof.sufficesComponents) termType (toExpr unit)
      (← Meta.mkListLit pairType premises) (← Integer.Examples.quoteTerm conclusion)
      (← quoteProof justification) (← quoteProof rest)
  | .caseOf name unit condition proof rest => do
    return mkApp6 (mkConst ``ProfiledProof.caseOf) termType (quoteStepName name) (toExpr unit)
      (← Integer.Examples.quoteTerm condition) (← quoteProof proof) (← quoteProof rest)
  | .have unit antecedent fact conclusion justification rest => do
    return mkAppN (mkConst ``ProfiledProof.have) #[termType, toExpr unit,
      ← Integer.Examples.quoteTerm antecedent, ← Integer.Examples.quoteTerm fact,
      ← Integer.Examples.quoteTerm conclusion, ← quoteProof justification, ← quoteProof rest]
  | .namedHave name unit antecedent fact conclusion justification rest => do
    return mkAppN (mkConst ``ProfiledProof.namedHave) #[termType, quoteStepName name, toExpr unit,
      ← Integer.Examples.quoteTerm antecedent, ← Integer.Examples.quoteTerm fact,
      ← Integer.Examples.quoteTerm conclusion, ← quoteProof justification, ← quoteProof rest]
  | .namedSufficesFormula name unit formula justification rest => do
    return mkApp6 (mkConst ``ProfiledProof.namedSufficesFormula) termType (quoteStepName name)
      (toExpr unit) (← Integer.Examples.quoteTerm formula) (← quoteProof justification)
      (← quoteProof rest)
  | .namedSufficesSequent name unit premises conclusion justification rest => do
    return mkAppN (mkConst ``ProfiledProof.namedSufficesSequent) #[termType, quoteStepName name,
      toExpr unit, ← Meta.mkListLit termType (← premises.mapM Integer.Examples.quoteTerm),
      ← Integer.Examples.quoteTerm conclusion, ← quoteProof justification, ← quoteProof rest]

/-- A short name for a refusal of the shared front end. -/
def describe : ProfileDiagnostic → String
  | .frontEnd (.stepNotInScope _ level label) => s!"stepNotInScope <{level}>{label}"
  | .frontEnd (.factNotInScope _ name) => s!"factNotInScope {name}"
  | .frontEnd .imports => "imports"
  | .structuredProof unit => s!"structuredProof {unit}"
  | .unsupportedStep unit => s!"unsupportedStep {unit}"
  | .frontEnd (.unsupportedSuffices unit) => s!"unsupportedSuffices {unit}"
  | .frontEnd (.unsupportedCase unit) => s!"unsupportedCase {unit}"
  | .frontEnd (.unsupportedHave unit) => s!"unsupportedHave {unit}"
  | .frontEnd (.duplicateStepLabel _ level label) => s!"duplicateStepLabel <{level}>{label}"
  | other => reprStr other

def editAll (text : String) (edits : List (String × String)) : Elab.Term.TermElabM String :=
  edits.foldlM (fun text (old, new) => Integer.Examples.edit text old new) text

/-- Run the shared front end on `text` with each edit applied in turn, and quote the proof
it resolves. -/
public def quoteResolved (text : String) (edits : List (String × String)) :
    Elab.Term.TermElabM Expr := do
  let resolved ← match Smt.Integer.Profile.prepareProof (← editAll text edits) "Gap" with
    | .ok resolved => pure resolved
    | .error e => throwError "front end refused: {describe e}"
  let context ← resolved.context.mapM fun fact => do
    return mkApp4 (mkConst ``ProfiledFact.mk) termType (quoteRef fact.ref)
      (quoteOrigin fact.origin) (← Integer.Examples.quoteTerm fact.formula)
  let context ← Meta.mkListLit (mkApp (mkConst ``ProfiledFact) termType) context
  return mkAppN (mkConst ``ProfiledTheorem.mk) #[termType, toExpr resolved.name, context,
    ← Integer.Examples.quoteTerm resolved.goal, ← quoteProof resolved.proof]

/-- The shared front end's refusal of `text` with each edit applied in turn. -/
public def refusedEdits (text : String) (edits : List (String × String)) :
    Elab.Term.TermElabM Expr := do
  match Smt.Integer.Profile.prepareProof (← editAll text edits) "Gap" with
  | .error e => return toExpr (describe e)
  | .ok _ => throwError "expected the shared front end to refuse"

/-- `prepareLeafWith`'s refusal of `text`. -/
public def leafRefusal (text : String) (edits : List (String × String)) :
    Elab.Term.TermElabM Expr := do
  match Smt.Integer.Profile.prepare (← editAll text edits) "Gap" with
  | .error e => return toExpr (describe e)
  | .ok _ => throwError "expected prepareLeafWith to refuse"

/-- `<1>1` proved by a nested block with its own step `<2>1`. -/
public def nested : String :=
  "<1>1. x + 1 <= y \\/ flag\n  <2>1. x < y \\/ flag\n    BY ONLY Gap!Lower\n" ++
  "  <2> QED BY ONLY <2>1\n<1> QED BY ONLY <1>1, Gap!Upper, Width, Small"

/-- Replace `Gap`'s leaf proof with `structured`, then apply `edits`. -/
public def withStructured (edits : List (String × String)) : List (String × String) :=
  ("BY ONLY Gap!Lower, Gap!Upper, Width, Small", structured) :: edits

end

set_option maxRecDepth 8192

/-! ## The proof as the shared front end resolves it -/

/-- The result of `ProofFrontEnd.prepareProofWith` under the integer profile, quoted. -/
@[expose] public def resolved : Profile.ResolvedProof :=
  by_elab (quoteResolved Integer.Leaf.Examples.source
    [("BY ONLY Gap!Lower, Gap!Upper, Width, Small", structured)])

/-- The theorem's context is that of the leaf proof. -/
example : resolved.context.map (·.ref) = Integer.Profile.Examples.resolved.context.map (·.ref) := by
  decide +kernel

/-- One step `<1>1` with a leaf citing `Gap!Lower`, then `QED` citing `<1>1`, `Gap!Upper`,
`Width` and `Small`. Every leaf keeps the three `NEW` domains under `ONLY`. -/
example : (match resolved.proof with
    | .step name _ (.leaf stepStatus stepUsable) (.leaf qedStatus qedUsable) =>
      some (name, stepStatus, stepUsable, qedStatus, qedUsable)
    | _ => none) = some (⟨1, "1"⟩,
      .byFacts true [.hypothesis "Lower"],
      [.hypothesis "Lower", .domain 5, .domain 7, .domain 9],
      .byFacts true [.step ⟨1, "1"⟩, .hypothesis "Upper", .assumption 1, .assumption 2],
      [.step ⟨1, "1"⟩, .hypothesis "Upper", .assumption 1, .assumption 2, .domain 5,
        .domain 7, .domain 9]) := by
  decide +kernel

/-- The typed proof, each leaf checked against the shared selection over its own scope. -/
@[expose] public def proof : Steps.Proof := (Profile.toProof resolved).toOption.get (by decide +kernel)

/-- The theorem is the one the leaf proof of `Integer.Leaf.Examples` proves. -/
public theorem same_statement : proof.statement = Integer.Leaf.Examples.leaf.statement := by rfl

example : proof.leaves.length = 2 := by decide +kernel

/-- The leaf of `<1>1`. -/
@[expose] public def stepLeaf : ByOnly := proof.leaves[0]'(by decide +kernel)

/-- The `QED` leaf. -/
@[expose] public def qedLeaf : ByOnly := proof.leaves[1]'(by decide +kernel)

public theorem leaves_eq : proof.leaves = [stepLeaf, qedLeaf] := by rfl

/-- The step's proof proves its formula from the theorem's context, without the step. -/
example : stepLeaf.statement.facts.length = 10 ∧
    stepLeaf.usable.map (·.origin) = [.domain, .domain, .domain, .hypothesis (some "Lower")] := by
  decide +kernel

/-- `QED` proves the goal from the theorem's context and the step. -/
example : qedLeaf.statement.facts.map (·.origin) =
    resolved.context.map (·.origin) ++ [.step 1 "1"] ∧
    qedLeaf.usable.map (·.origin) =
    [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain, .domain,
      .hypothesis (some "Upper"), .step 1 "1"] := by
  decide +kernel

/-- The step's formula is the step leaf's goal and the `QED` leaf's last fact. -/
example : qedLeaf.statement.facts.getLast?.map (·.term) = some stepLeaf.statement.goal := by
  rfl

/-! ## Typing and certificates, bound to each leaf's obligation -/

public theorem ok_get {ε α : Type} {e : Except ε α} (h : e.toOption.isSome) :
    e = .ok (e.toOption.get h) := by
  cases e with
  | ok => rfl
  | error => simp [Except.toOption] at h

@[expose] public def stepAdmitted : Admitted := stepLeaf.admit.toOption.get (by decide +kernel)
@[expose] public def qedAdmitted : Admitted := qedLeaf.admit.toOption.get (by decide +kernel)

public theorem step_admit : stepLeaf.admit = .ok stepAdmitted := ok_get _
public theorem qed_admit : qedLeaf.admit = .ok qedAdmitted := ok_get _

/-- The step leaf types only `x`, `y` and `flag`: `d` is not in its usable facts. -/
example : stepAdmitted.problem.context.map (·.2) = [.int, .int, .bool] := by decide +kernel
example : qedAdmitted.problem.context.map (·.2) = [.int, .int, .int, .bool] := by decide +kernel

/-- Variables `1`–`3` are `x < y`, `flag` and `x + 1 ≤ y`; `4` and `5` name `Gap!Lower` and
the step's formula; the last clause is the negated formula. -/
@[expose] public def stepCnf : CNF :=
  [[-4, 1, 2], [4, -1], [4, -2], [4], [-5, 3, 2], [5, -3], [5, -2], [-5]]

public theorem step_cnf : stepAdmitted.encoding.cnf = stepCnf := by decide +kernel

/-- Variables `1`–`4` are `d ≤ 1`, `y < x + d`, `flag` and `x + 1 ≤ y`; `5` and `6` name
`Gap!Upper` and `<1>1`; the last clause is the negated goal. -/
public theorem qed_cnf : qedAdmitted.encoding.cnf = Integer.Leaf.Examples.directCnf := by
  decide +kernel

/-- `¬(x < y) ∨ x + 1 ≤ y`. -/
@[expose] public def successor : Clause stepAdmitted.encoding.atoms :=
  [⟨⟨0, by decide +kernel⟩, false⟩, ⟨⟨2, by decide +kernel⟩, true⟩]

/-- `¬(x + 1 ≤ y) ∨ ¬(y < x + d) ∨ ¬(d ≤ 1)`. -/
@[expose] public def integral : Clause qedAdmitted.encoding.atoms :=
  [⟨⟨3, by decide +kernel⟩, false⟩, ⟨⟨1, by decide +kernel⟩, false⟩,
    ⟨⟨0, by decide +kernel⟩, false⟩]

@[expose] public def stepCertificate : Certificate stepLeaf := .ofAdmit step_admit [successor]
@[expose] public def qedCertificate : Certificate qedLeaf := .ofAdmit qed_admit [integral]

/-- Farkas weights for `x - y ≤ -1` and `y - x - 1 ≤ -1`. -/
@[expose] public def successorWeights : Arith.Certificate := .farkas [1, 1]

/-- Farkas weights for `x - y ≤ -1`, `y - x - d ≤ -1` and `d ≤ 1`. -/
@[expose] public def integralWeights : Arith.Certificate := .farkas [1, 1, 1]

public theorem successor_checks :
    Arith.checkClause leafKey _ successor successorWeights = true := by decide +kernel

public theorem integral_checks :
    Arith.checkClause leafKey _ integral integralWeights = true := by decide +kernel

/-- `¬<1>1` (8) gives `¬(x + 1 ≤ y)` (6) and `¬flag` (7); `Gap!Lower` (4, 1) gives `x < y`;
the lemma (9) is then falsified. -/
@[expose] public def stepRefutation : List LRAT.Step := [.add 10 [] [8, 6, 7, 4, 1, 9]]

/-- `¬flag` (10) and `Gap!Upper` (5, 2) give `y < x + d`; `<1>1` (9, 6) gives `x + 1 ≤ y`;
`d ≤ 1` is unit (1); the lemma (11) is then falsified. -/
@[expose] public def qedRefutation : List LRAT.Step := [.add 12 [] [10, 5, 2, 9, 6, 1, 11]]

public theorem step_refutation_checks : LRAT.check stepCertificate.input.cnf stepRefutation = true := by
  decide +kernel

public theorem qed_refutation_checks : LRAT.check qedCertificate.input.cnf qedRefutation = true := by
  decide +kernel

/-- The step's proof: its usable facts entail its formula. -/
public theorem step_valid (policy : Policy.{u}) : stepLeaf.Valid policy :=
  stepCertificate.valid_of_lrat
    (fun _ hC => ⟨successorWeights, (List.mem_singleton.mp hC) ▸ successor_checks⟩)
    stepRefutation step_refutation_checks policy

/-- `QED`: its usable facts, `<1>1` among them, entail the goal. -/
public theorem qed_valid (policy : Policy.{u}) : qedLeaf.Valid policy :=
  qedCertificate.valid_of_lrat
    (fun _ hC => ⟨integralWeights, (List.mem_singleton.mp hC) ▸ integral_checks⟩)
    qedRefutation qed_refutation_checks policy

/-- The parsed theorem, by the cut rule from both certified leaves. -/
public theorem gap (policy : Policy.{u}) : proof.Valid policy :=
  Steps.Proof.valid_of_leaves fun leaf member => by
    rw [leaves_eq] at member
    rcases List.mem_cons.mp member with rfl | member
    · exact step_valid policy
    · rcases List.mem_singleton.mp member with rfl
      exact qed_valid policy

/-! ## Controls: the default paths are unchanged -/

/-- `prepareLeafWith` still refuses a structured proof. -/
example : (by_elab (leafRefusal Integer.Leaf.Examples.source
    [("BY ONLY Gap!Lower, Gap!Upper, Width, Small", structured)]) : String) =
    "structuredProof 4" := rfl

/-- The leaf proof resolves to the leaf `prepareLeafWith` resolves, and to the same typed leaf. -/
@[expose] public def leafProof : Profile.ResolvedProof := by_elab (quoteResolved Integer.Leaf.Examples.source [])

example : (match leafProof.proof with
    | .leaf status usable => some (status, usable)
    | _ => none) =
    some (Integer.Profile.Examples.resolved.status, Integer.Profile.Examples.resolved.usable) := by
  decide +kernel
example : (Profile.toProof leafProof).toOption.map (·.leaves) =
    some [Integer.Profile.Examples.leaf] := by rfl

/-- Other steps are refused (`Integer.Suffices.Examples` admits an unnamed `SUFFICES F`, and
`Integer.SequentSuffices.Examples` an unnamed `SUFFICES ASSUME H PROVE F`). -/
example : (by_elab (refusedEdits Integer.Leaf.Examples.source
    [("BY ONLY Gap!Lower, Gap!Upper, Width, Small",
      "<1> SUFFICES ASSUME NEW z \\in Int PROVE x + 1 <= y \\/ flag\n  BY ONLY Gap!Upper, Width, Small\n" ++
      "<1> QED BY ONLY Gap!Lower")])
    : String) = "unsupportedStep 4" := rfl

/-! ## Controls: a step is used only when cited and established -/

@[expose] public def refusal (r : Profile.ResolvedProof) : Option Profile.Error :=
  match Profile.toProof r with
  | .ok _ => none
  | .error e => some e

/-- `<1>2` names no step. -/
example : (by_elab (refusedEdits Integer.Leaf.Examples.source
    (withStructured [("BY ONLY <1>1,", "BY ONLY <1>2,")])) : String) =
    "stepNotInScope <1>2" := rfl

/-- An `OMITTED`, `OBVIOUS` or missing step proof is refused, not assumed. -/
example : refusal (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withStructured [("  BY ONLY Gap!Lower\n", "  OMITTED\n")]))) = some (.status .omitted) := by
  decide +kernel
example : refusal (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withStructured [("  BY ONLY Gap!Lower\n", "  OBVIOUS\n")]))) = some (.status .obvious) := by
  decide +kernel
example : refusal (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withStructured [("  BY ONLY Gap!Lower\n", "")]))) = some (.status .missing) := by
  decide +kernel

/-- A Boolean test that tells two leaf obligations apart: whether they have as many
hypotheses and their encodings have the same atom table. -/
@[expose] public def sameTable (r : Except Leaf.Error Obligation) (o : Obligation) : Bool :=
  match r with
  | .ok o' =>
    match encode o', encode o with
    | .ok p', .ok p =>
      o'.hypotheses.length == o.hypotheses.length &&
        Silmaril.Logic.Smt.DPLLT.Clausification.Direct.sameAtoms atomTest
          (Silmaril.Logic.Smt.DPLLT.Clausification.Direct.encode (some atomTest)
            p'.assertions).atoms.formulas.toList
          (Silmaril.Logic.Smt.DPLLT.Clausification.Direct.encode (some atomTest)
            p.assertions).atoms.formulas.toList
    | _, _ => false
  | .error _ => false

public theorem unbound {r : Option (Except Leaf.Error Obligation)} {o : Obligation}
    (differs : r.map (sameTable · o) = some false) (same : sameTable (.ok o) o = true) :
    r ≠ some (.ok o) := by
  rintro rfl
  simp_all

/-- `QED` without `<1>1`: the step is not a usable fact, and the `QED` certificate is not
bound to the leaf. The leaf is invalid: `x = y = 0, d = 1, flag = FALSE`. -/
@[expose] public def uncited : Steps.Proof :=
  (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withStructured [("BY ONLY <1>1, ", "BY ONLY ")])))).toOption.get (by decide +kernel)

example : (uncited.leaves[1]?).map (fun leaf => leaf.usable.map (·.origin)) =
    some [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain, .domain,
      .hypothesis (some "Upper")] := by decide +kernel

public theorem uncited_unbound :
    (uncited.leaves[1]?).map (·.obligation) ≠ some (.ok qedCertificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

/-- `x + 2 <= y \/ flag` in place of the step: both leaves change, and neither certificate is
bound to them. The step leaf is invalid: `x = 0, y = 1, flag = FALSE`. -/
@[expose] public def changed : Steps.Proof :=
  (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withStructured [("<1>1. x + 1 <= y", "<1>1. x + 2 <= y")])))).toOption.get (by decide +kernel)

public theorem changed_step_unbound :
    (changed.leaves[0]?).map (·.obligation) ≠ some (.ok stepCertificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

public theorem changed_qed_unbound :
    (changed.leaves[1]?).map (·.obligation) ≠ some (.ok qedCertificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

/-! ## Controls: scope -/

/-- A step is not in scope in its own proof. -/
example : (by_elab (refusedEdits Integer.Leaf.Examples.source
    (withStructured [("  BY ONLY Gap!Lower\n", "  BY ONLY Gap!Lower, <1>1\n")])) : String) =
    "stepNotInScope <1>1" := rfl

/-- The steps of a step's proof are not in scope after it. -/
example : (by_elab (refusedEdits Integer.Leaf.Examples.source
    [("BY ONLY Gap!Lower, Gap!Upper, Width, Small",
      nested.replace "BY ONLY <1>1," "BY ONLY <2>1,")]) : String) =
    "stepNotInScope <2>1" := rfl

/-- With the nested proof, `QED`'s scope has `<1>1` only, and the nested leaves see `<2>1`
only after it. -/
@[expose] public def nestedProof : Steps.Proof :=
  (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    [("BY ONLY Gap!Lower, Gap!Upper, Width, Small", nested)]))).toOption.get (by decide +kernel)

example : nestedProof.leaves.map (fun leaf =>
    (leaf.statement.facts.filter (fun fact => fact.origin matches .step ..)).map (·.origin)) =
    [[], [.step 2 "1"], [.step 1 "1"]] := by decide +kernel

/-- A `USE` inside the step's proof does not reach `QED`; at the block level it does. -/
@[expose] public def usedInside : Profile.ResolvedProof :=
  by_elab (quoteResolved Integer.Leaf.Examples.source
    (withStructured [("  BY ONLY Gap!Lower\n", "  <2> USE Spare\n  <2> QED BY ONLY Gap!Lower\n"),
      ("<1> QED BY ONLY", "<1> QED BY")]))

@[expose] public def usedOutside : Profile.ResolvedProof :=
  by_elab (quoteResolved Integer.Leaf.Examples.source
    (withStructured [("<1> QED BY ONLY", "<1> USE Spare\n<1> QED BY")]))

def qedUsable (r : Profile.ResolvedProof) : List FactRef :=
  match r.proof with
  | .step _ _ _ (.leaf _ usable) => usable
  | _ => []

example : (qedUsable usedInside).contains (.assumption 3) = false := by decide +kernel
example : (qedUsable usedOutside).contains (.assumption 3) = true := by decide +kernel
/-- Plain `BY` is refused by the adapter in both. -/
example : (refusal usedInside).isSome && (refusal usedOutside).isSome := by decide +kernel

end Silmaril.ProofFormats.TLA.Integer.Steps.Examples
