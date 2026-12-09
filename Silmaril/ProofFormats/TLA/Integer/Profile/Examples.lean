module

public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf.Thms
public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Profile.Defs
public import Silmaril.ProofFormats.TLA.Integer.Leaf.Examples
import Silmaril.Logic.SAT.LRAT.Thms
import Lean
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
public meta import Silmaril.ProofFormats.TLA.Integer.Examples
public meta import Silmaril.ProofFormats.TLA.Integer.Leaf.Examples
public meta import Silmaril.Logic.Temporal.TLA.Smt.Integer.Profile.Defs
public meta import Lean

/-! # The `ScopedGap` leaf through the shared proof front end

`Integer.Leaf.Examples` certifies the leaf `BY ONLY Gap!Lower, Gap!Upper, Width, Small` of
`ScopedGap.Gap` with the integer bridge's own projection. Here the same module goes through
`ProofFrontEnd.prepareLeafWith` under the opt-in integer `LoweringProfile`
(`Smt.Integer.Profile.prepare`): the shared front end accepts the pinned `EXTENDS Integers`,
declares the theorem's `NEW x \in Int`, `NEW y \in Int` and `NEW flag \in BOOLEAN` as
declaration domains, resolves the four citations with its own `Names`, and selects the usable
facts with its `Scope`. Its result is quoted (`resolved`); the kernel then

* converts it to a typed `Leaf.ByOnly` and checks that the front end's selection is the
  shared `LeafScope.usableFacts` one (`Profile.toLeaf`);
* types the usable facts alone, encodes them, and checks a certificate bound to exactly
  that obligation (`certificate`, `leaf_valid`, `gap`).

The default `prepare` still refuses the module (`EXTENDS`), and the front end produces the
same leaf as the bridge's own projection (`same_leaf`).

Controls: the shared front end's diagnostics for a misspelt or foreign label, an unknown or
self citation, `DEF`, a definition in scope, a structured proof, `NEW` outside the theorem,
an unpinned `EXTENDS`; the adapter's refusals for `OMITTED`, `OBVIOUS`, a missing proof,
plain `BY` and an earlier theorem; `USE` dropped by `ONLY`; typing from the usable facts
only; and a certificate that cannot be bound to a weaker leaf.
-/

namespace Silmaril.ProofFormats.TLA.Integer.Profile.Examples

open Silmaril.Logic.Temporal.TLA
open Smt.Integer Smt.Integer.Leaf DataElab DataElab.Tagged Resolution
open ProofFrontEnd (FactRef ProfiledFact ProfiledLeaf ProfileDiagnostic Diagnostic)
open LeafScope (Origin)
open Silmaril.Logic.Smt.DPLLT (Arith.Certificate Arith.checkClause Clause)
open Silmaril.Logic.SAT (CNF LRAT.Step LRAT.check)

universe u

/-- The module of `Integer.Leaf.Examples`, unchanged. -/
@[expose] public def source : String := Integer.Leaf.Examples.source

meta section

open Lean

deriving instance ToExpr for ProofFrontEnd.StepName
deriving instance ToExpr for ProofFrontEnd.FactRef
deriving instance ToExpr for ProofFrontEnd.Unresolved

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

/-- A short name for a refusal of the shared front end. -/
def describe : ProfileDiagnostic → String
  | .frontEnd .imports => "imports"
  | .frontEnd (.unsupportedStatement unit) => s!"unsupportedStatement {unit}"
  | .frontEnd (.hypothesisNotInScope _ owner label) => s!"hypothesisNotInScope {owner}!{label}"
  | .frontEnd (.factNotInScope _ name) => s!"factNotInScope {name}"
  | .frontEnd (.definitionNotInScope _ name) => s!"definitionNotInScope {name}"
  | .frontEnd (.resolution _) => "resolution"
  | .frontEnd (.nameConflict _ _) => "nameConflict"
  | .structuredProof unit => s!"structuredProof {unit}"
  | .definitionInScope unit => s!"definitionInScope {unit}"
  | .missingTheorem name => s!"missingTheorem {name}"
  | .lowering unit _ => s!"lowering {unit}"
  | other => reprStr other

/-- Run the shared front end under the integer profile and quote the leaf it resolves. -/
public def quoteResolved (text : String) : Elab.Term.TermElabM Expr := do
  let resolved ← match Smt.Integer.Profile.prepare text "Gap" with
    | .ok resolved => pure resolved
    | .error e => throwError "front end refused: {describe e}"
  let context ← resolved.context.mapM fun fact => do
    return mkApp4 (mkConst ``ProfiledFact.mk) termType (toExpr fact.ref) (quoteOrigin fact.origin)
      (← Integer.Examples.quoteTerm fact.formula)
  let context ← Meta.mkListLit (mkApp (mkConst ``ProfiledFact) termType) context
  return mkAppN (mkConst ``ProfiledLeaf.mk) #[termType, toExpr resolved.name, context,
    ← Integer.Examples.quoteTerm resolved.goal, toExpr resolved.status, toExpr resolved.usable]

public def quoteEdited (text : String) (edits : List (String × String)) :
    Elab.Term.TermElabM Expr := do
  quoteResolved (← edits.foldlM (fun text (old, new) => Integer.Examples.edit text old new) text)

/-- The shared front end's refusal of `text` with each edit applied in turn. -/
public def refusedEdits (text : String) (edits : List (String × String)) :
    Elab.Term.TermElabM Expr := do
  let text ← edits.foldlM (fun text (old, new) => Integer.Examples.edit text old new) text
  match Smt.Integer.Profile.prepare text "Gap" with
  | .error e => return toExpr (describe e)
  | .ok _ => throwError "expected the shared front end to refuse"

/-- The default `prepare`'s refusal of `text` with each edit applied in turn. -/
public def defaultRefusal (text : String) (edits : List (String × String)) :
    Elab.Term.TermElabM Expr := do
  let text ← edits.foldlM (fun text (old, new) => Integer.Examples.edit text old new) text
  match ProofFrontEnd.prepare text with
  | .error .imports => return toExpr "imports"
  | .error (.unsupportedStatement unit) => return toExpr s!"unsupportedStatement {unit}"
  | .error e => return toExpr (reprStr e)
  | .ok _ => throwError "expected the default front end to refuse"

end

set_option maxRecDepth 8192

/-! ## The leaf as the shared front end resolves it -/

/-- The result of `ProofFrontEnd.prepareLeafWith` under the integer profile, quoted. -/
@[expose] public def resolved : Profile.Resolved := by_elab quoteResolved source

/-- The theorem's context: three assumptions (source units 1–3), the three `NEW` domains and
four hypotheses, the last one unlabelled and so not citable. -/
example : resolved.context.map (·.ref) =
    [some (.assumption 1), some (.assumption 2), some (.assumption 3), some (.domain 5),
      some (.domain 7), some (.domain 9), some (.hypothesis "Lower"), some (.hypothesis "Upper"),
      some (.hypothesis "Noise"), none] := by decide +kernel

/-- `resolveLeaf` reads the four citations, and `Scope.usable` keeps them and the three
declaration domains. -/
example : resolved.status = .byFacts true
    [.hypothesis "Lower", .hypothesis "Upper", .assumption 1, .assumption 2] [] := by
  decide +kernel

example : resolved.usable = [.hypothesis "Lower", .hypothesis "Upper", .assumption 1,
    .assumption 2, .domain 5, .domain 7, .domain 9] := by decide +kernel

/-- The typed leaf, checked against the shared selection. -/
@[expose] public def leaf : ByOnly := (Profile.toLeaf resolved).toOption.get (by decide +kernel)

example : leaf.usable.map (·.origin) =
    [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain, .domain,
      .hypothesis (some "Lower"), .hypothesis (some "Upper")] := by decide +kernel

/-- Both front ends produce the same leaf, term for term. -/
public theorem same_leaf : leaf = Integer.Leaf.Examples.leaf := by rfl

/-! ## Typing and the certificate, bound to this leaf's obligation -/

@[expose] public def admitted : Admitted := leaf.admit.toOption.get (by decide +kernel)

theorem ok_get {ε α : Type} {e : Except ε α} (h : e.toOption.isSome) :
    e = .ok (e.toOption.get h) := by
  cases e with
  | ok => rfl
  | error => simp [Except.toOption] at h

public theorem admit_eq : leaf.admit = .ok admitted := ok_get _

/-- Sorts come from the usable facts: `d` from the cited `Width`, the rest from the domains. -/
example : admitted.problem.context.map (·.2) = [.int, .int, .int, .bool] := by decide +kernel

public theorem direct_cnf : admitted.encoding.cnf = Integer.Leaf.Examples.directCnf := by
  decide +kernel

/-- `¬(x < y) ∨ ¬(y < x + d) ∨ ¬(d ≤ 1)` over this leaf's atom table. -/
@[expose] public def integral : Clause admitted.encoding.atoms :=
  [⟨⟨1, by decide +kernel⟩, false⟩, ⟨⟨3, by decide +kernel⟩, false⟩,
    ⟨⟨0, by decide +kernel⟩, false⟩]

/-- The lemma bound to exactly `leaf.obligation`. -/
@[expose] public def certificate : Certificate leaf := .ofAdmit admit_eq [integral]

public theorem integral_checks :
    Arith.checkClause leafKey _ integral Integer.Leaf.Examples.weights = true := by
  decide +kernel

public theorem refutation_checks :
    LRAT.check certificate.input.cnf Integer.Leaf.Examples.refutation = true := by
  decide +kernel

/-- The leaf the shared front end resolved: its usable facts entail its goal. -/
public theorem leaf_valid (policy : Policy.{u}) : leaf.Valid policy :=
  certificate.valid_of_lrat
    (fun _ hC => ⟨Integer.Leaf.Examples.weights, (List.mem_singleton.mp hC) ▸ integral_checks⟩)
    Integer.Leaf.Examples.refutation refutation_checks policy

/-- The parsed theorem. -/
public theorem gap (policy : Policy.{u}) : leaf.statement.obligation.Valid policy :=
  ByOnly.valid_statement (leaf_valid policy)

/-! ## Controls: the default profile is unchanged -/

example : (by_elab defaultRefusal source [] : String) = "imports" := rfl
/-- Without `EXTENDS`, the default profile still refuses the theorem's `NEW`. -/
example : (by_elab defaultRefusal source [("EXTENDS Integers\n", "")] : String) =
    "unsupportedStatement 4" := rfl

/-! ## Controls: the shared front end's refusals -/

def proofText : String := "BY ONLY Gap!Lower, Gap!Upper, Width, Small"

example : (by_elab refusedEdits source [("EXTENDS Integers", "EXTENDS Integers, Sequences")]
    : String) = "imports" := rfl
example : (by_elab refusedEdits source [("Gap!Upper,", "Gap!Uper,")] : String) =
    "hypothesisNotInScope Gap!Uper" := rfl
example : (by_elab refusedEdits source [("Gap!Upper,", "Other!Upper,")] : String) =
    "hypothesisNotInScope Other!Upper" := rfl
example : (by_elab refusedEdits source [(", Small\n", ", Smal\n")] : String) =
    "factNotInScope Smal" := rfl
/-- The theorem's own name is not a fact of its proof. -/
example : (by_elab refusedEdits source [("BY ONLY Gap!Lower,", "BY ONLY Gap, Gap!Lower,")]
    : String) = "factNotInScope Gap" := rfl
/-- `DEF` names no definition: none may be in scope. -/
example : (by_elab refusedEdits source [(", Small\n", ", Small DEF Spare\n")] : String) =
    "definitionNotInScope Spare" := rfl
/-- An operator definition in scope would be unfolded by lowering whether or not the leaf
names it, so the profile refuses the module. -/
example : (by_elab refusedEdits source [("\nTHEOREM Gap", "\nNext(a) == a + d\nTHEOREM Gap"),
    ("y < x + d \\/", "y < Next(x) \\/")] : String) = "definitionInScope 4" := rfl
example : (by_elab refusedEdits source [(proofText, "<1> QED " ++ proofText)]
    : String) = "structuredProof 4" := rfl
/-- Only the theorem being proved may declare `NEW`: an earlier theorem's `NEW` would be
visible to it. -/
example : (by_elab refusedEdits source [("\nTHEOREM Gap",
      "\nTHEOREM Before == ASSUME NEW z \\in Int PROVE z = z\nOMITTED\nTHEOREM Gap")]
    : String) = "unsupportedStatement 4" := rfl
/-- The theorem's name cannot be a module constant, even when only `NEW` declarations
precede its goal. -/
example : (by_elab refusedEdits source [("CONSTANT d", "CONSTANT d, Gap"),
    (",\n                      Lower :: x < y \\/ flag,\n                      Upper :: y < x + d \\/ flag,\n" ++
      "                      Noise :: x * y # 7,\n                      x = y", "")] : String) = "nameConflict" := rfl
/-- A `NEW` constant cannot shadow a module constant. -/
example : (by_elab refusedEdits source [("NEW x \\in Int,", "NEW x \\in Int, NEW d \\in Int,")]
    : String) = "resolution" := rfl

/-! ## Controls: leaves the adapter refuses -/

/-- The adapter's refusal, if any. -/
def refusal (r : Profile.Resolved) : Option Profile.Error :=
  match Profile.toLeaf r with
  | .ok _ => none
  | .error e => some e

example : refusal (by_elab quoteEdited source [(proofText, "OMITTED")]) =
    some (.status .omitted) := by decide +kernel
example : refusal (by_elab quoteEdited source [(proofText, "OBVIOUS")]) =
    some (.status .obvious) := by decide +kernel
example : refusal (by_elab quoteEdited source [(proofText, "")]) =
    some (.status .missing) := by decide +kernel
example : refusal (by_elab quoteEdited source [("BY ONLY Gap!Lower", "BY Gap!Lower")]) =
    some (.status (.byFacts false
      [.hypothesis "Lower", .hypothesis "Upper", .assumption 1, .assumption 2])) := by
  decide +kernel
/-- An earlier theorem resolves as a fact of the front end, but this profile proves no other
statement. -/
example : refusal (by_elab quoteEdited source [("\nTHEOREM Gap",
      "\nTHEOREM Bounded == d <= 1 OMITTED\nTHEOREM Gap"),
      (", Small\n", ", Bounded\n")]) = some (.citation (.theoremDecl 4)) := by decide +kernel

/-- A module `USE` is dropped by `ONLY`: the same usable facts. -/
@[expose] public def used : Profile.Resolved :=
  by_elab quoteEdited source [("\nTHEOREM Gap", "\nUSE Spare\nTHEOREM Gap")]

example : used.usable = resolved.usable := by decide +kernel
example : refusal used = none := by decide +kernel

/-- With plain `BY`, the shared scope adds the `USE`d `Spare`; the adapter refuses the leaf. -/
@[expose] public def usedPlain : Profile.Resolved :=
  by_elab quoteEdited source [("\nTHEOREM Gap", "\nUSE Spare\nTHEOREM Gap"),
    ("BY ONLY Gap!Lower", "BY Gap!Lower")]

example : usedPlain.usable.contains (.assumption 3) = true := by decide +kernel
example : (refusal usedPlain).isSome = true := by decide +kernel

/-! ## Controls: typing and binding -/

def leafRefusal (r : Profile.Resolved) : Option Leaf.Error :=
  match Profile.toLeaf r with
  | .ok leaf => match leaf.admit with
    | .ok _ => none
    | .error e => some e
  | .error _ => none

/-- Without `Width`, `d` has no sort in the usable facts: `Small` is refused. -/
example : leafRefusal
    (by_elab quoteEdited source [("Gap!Upper, Width, Small", "Gap!Upper, Small")]) =
    some (.encoding (.unsupportedHypothesis 0)) := by decide +kernel

/-- Without `Gap!Lower` the leaf has six usable facts, so the certificate's seven-premise
obligation is not its obligation. -/
@[expose] public def weaker : ByOnly :=
  (Profile.toLeaf (by_elab quoteEdited source [("BY ONLY Gap!Lower, ", "BY ONLY ")])).toOption.get
    (by decide +kernel)

public theorem weaker_unbound : weaker.obligation ≠ .ok certificate.input.admitted.obligation :=
  fun h => by
    have := congrArg (fun r : Except Leaf.Error Obligation => r.toOption.map (·.hypotheses.length)) h
    revert this
    decide +kernel

end Silmaril.ProofFormats.TLA.Integer.Profile.Examples
