module

public import Silmaril.ProofFormats.TLA.Integer.Refusal
public import Silmaril.ProofFormats.TLA.Integer.Steps.Examples
public meta import Silmaril.ProofFormats.TLA.Integer.ProofEdits
public meta import Silmaril.ProofFormats.TLA.Integer.Steps.Examples
import Silmaril.Logic.LinArith.Integer.Thms
import Silmaril.Logic.SAT.LRAT.Thms
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
public meta import Lean

/-! # Named `CASE` steps with arithmetic branches, certified through the profiled front end

The theorem `Gap` of `Integer.Leaf.Examples`, whose goal is `flag`, with this proof in place
of its leaf:

```
<1>1. CASE x < y
  BY ONLY <1>1, Gap!Upper, Width, Small
<1>2. CASE y <= x
  BY ONLY <1>2, Gap!Lower
<1> QED BY ONLY <1>1, <1>2
```

This is proof `CASE`, a proof step (TLA+2 §7.4.2), not the expression `CASE p -> e [] …`.
TLA+2 and tlapm at the pinned commit read it as follows:

* **The step is a judgment.** tlapm's `Proof.Simplify` turns `CASE P` into the assertion
  `ASSUME P PROVE G`, for the current goal `G`.
* **A branch's proof.** It proves `G`, and `P` is its assumption. The step is named, so
  `Proof.Gen.prove_assertion` hides `P` and binds the step's name to it: `P` is usable only
  through `<1>1` (or `<1>2`), which `BY ONLY` keeps.
* **After the step.** `Proof.Gen.use_assertion` adds the judgment `ASSUME P PROVE G` as a
  fact, hidden behind the same name; `P` is not a fact there. The SMT back end prints a
  judgment with one visible assumption as `(=> P G)`.
* **Exhaustiveness.** No `CASE` step claims that the cases cover every valuation. tlapm
  checks nothing at the steps: the `QED` obligation has the judgments as facts, and the back
  end proves `G` from them, which is where the cases are shown to be exhaustive.

The kernel follows that reading (`Steps.Tree.caseOf`):

* it builds the branch `P => G` itself (`Steps.conditional`), from the step's `P` and the
  current goal, and only where `P` is a Boolean of the typed fragment over the facts before
  the step (`Steps.decides`);
* the cut `Steps.Statement.valid_of_caseOf` proves the branch in every valuation of the
  context from the step's proof, so the branch is never assumed;
* exhaustiveness is part of the `QED` leaf's own obligation, certified like any other.

All three leaves need arithmetic:

* `<1>1` needs integrality: `x < y`, `y < x + d` and `d ≤ 1` are inconsistent over the
  integers, not over the rationals (`x = 0, y = 1/2, d = 1`);
* `<1>2` needs `¬(x < y) ∨ ¬(y ≤ x)`;
* `QED` needs `x < y ∨ y ≤ x`: with the branches alone, `flag` does not follow
  propositionally, since `x < y` and `y ≤ x` are different atoms.

`ProofFrontEnd.prepareProofWith` resolves the proof under the integer profile
(`ProfiledProof.caseOf`), the result is quoted (`resolved`), and the kernel converts it with
the default `Profile.toProof`, certifies each leaf from exactly its usable facts, and proves
the theorem by the cut (`gap`). `gap_by_cases` proves it again by disjunction elimination
(`Steps.Statement.valid_of_cases`), with the two branch certificates and a separate
certificate for `x < y \/ y <= x`.

Controls:

* **Uncovered cases.** `QED BY ONLY <1>1` drops the second branch, and `CASE y < x` leaves
  `x = y` uncovered: the `QED` certificate is bound to neither (`uncovered_unbound`,
  `gapped_qed_unbound`). Each `QED` is invalid (`x = y = 0, flag = FALSE`).
* **Incomplete branches.** `OMITTED`, missing and `OBVIOUS` branch proofs and `QED`s are
  refused (`Error.status`), not assumed.
* **Changed guard and conclusion.** `CASE x <= y` changes `<1>1` and `QED`
  (`guard_branch_unbound`, `guard_qed_unbound`). Cases inside the proof of a step
  `flag \/ x = y` prove that step's formula, and their branches are `P => (flag \/ x = y)`
  (`conclusion_*`).
* **Leakage.** `P` is a fact only of its own branch's proof and of the steps inside it. After
  the step, `<1>1` names the branch, never `P`; neither reaches an enclosing block. A branch
  proof that does not cite its own step does not have `P` (`dropped_unbound`), and plain `BY`
  is refused by the default and by `LeafPolicy.sequent`, since neither fact is made usable by
  the context.
* **Binding.** An unnamed `CASE` gives `unsupportedCase`, a condition outside the typed
  fragment `Error.premise`, an unknown step `stepNotInScope`, and `DEF`
  `definitionNotInScope`.
-/

namespace Silmaril.ProofFormats.TLA.Integer.Case.Examples

open Silmaril.Logic.Temporal.TLA
open Smt.Integer Smt.Integer.Leaf DataElab DataElab.Tagged Resolution
open ProofFrontEnd (FactRef ProfiledProof)
open LeafScope (Origin Citation LeafPolicy)
open Silmaril.Logic.Smt.DPLLT (Arith.checkClause Arith.Certificate Clause)
open Silmaril.Logic.SAT (LRAT.check)
open Integer.Steps.Examples (quoteResolved refusal unbound)
open Integer.Suffices.Examples (withProof)
open Integer.SequentSuffices.Examples (refusalWith)

universe u

meta section

/-- The proof of `Gap` by two named `CASE` steps. -/
public def caseProof : String :=
  "<1>1. CASE x < y\n  BY ONLY <1>1, Gap!Upper, Width, Small\n" ++
  "<1>2. CASE y <= x\n  BY ONLY <1>2, Gap!Lower\n<1> QED BY ONLY <1>1, <1>2"

/-- Replace `Gap`'s leaf proof with `caseProof`, then apply `edits`. -/
public def withCases (edits : List (String × String)) : List (String × String) :=
  withProof caseProof edits

end

set_option maxRecDepth 8192

/-! ## The proof as the shared front end resolves it -/

@[expose] public def resolved : Profile.ResolvedProof :=
  by_elab (quoteResolved Integer.Leaf.Examples.source (withCases []))

/-- Inside each branch's proof the step's name cites its condition (`FactRef.caseCondition`);
at `QED` it cites the branch (`FactRef.branch`). -/
example : (match resolved.proof with
    | .caseOf first firstUnit _ (.leaf firstStatus _)
        (.caseOf second secondUnit _ (.leaf secondStatus _) (.leaf qedStatus _)) =>
      some (first, second, firstStatus == .byFacts true [.caseCondition firstUnit,
          .hypothesis "Upper", .assumption 1, .assumption 2],
        secondStatus == .byFacts true [.caseCondition secondUnit, .hypothesis "Lower"],
        qedStatus == .byFacts true [.branch firstUnit, .branch secondUnit])
    | _ => none) = some (⟨1, "1"⟩, ⟨1, "2"⟩, true, true, true) := by
  decide +kernel

/-- The typed proof, under the default policy. -/
@[expose] public def proof : Steps.Proof := (Profile.toProof resolved).toOption.get (by decide +kernel)

public theorem same_statement : proof.statement = Integer.Leaf.Examples.leaf.statement := by rfl

/-- The two conditions, lowered by the front end. -/
@[expose] public def firstCondition : Term :=
  match proof.tree with
  | .caseOf _ _ condition _ _ => condition
  | _ => .boolean false

@[expose] public def secondCondition : Term :=
  match proof.tree with
  | .caseOf _ _ _ _ (.caseOf _ _ condition _ _) => condition
  | _ => .boolean false

/-- Both conditions are decided over the context before their steps, so both branches are
facts after them. -/
public theorem first_decided : Steps.decides proof.statement firstCondition = true := by
  decide +kernel

public theorem second_decided : Steps.decides proof.statement secondCondition = true := by
  decide +kernel

example : proof.leaves.length = 3 := by decide +kernel

@[expose] public def firstLeaf : ByOnly := proof.leaves[0]'(by decide +kernel)
@[expose] public def secondLeaf : ByOnly := proof.leaves[1]'(by decide +kernel)
@[expose] public def qedLeaf : ByOnly := proof.leaves[2]'(by decide +kernel)

public theorem leaves_eq : proof.leaves = [firstLeaf, secondLeaf, qedLeaf] := by rfl

/-- `<1>1`'s proof: its citations, the domains and `x < y`, with the theorem's goal. -/
public theorem first_usable : firstLeaf.usable.map (·.origin) =
    [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain, .domain,
      .hypothesis (some "Upper"), .condition 1 "1"] := by
  decide +kernel

/-- `<1>2`'s proof: `Gap!Lower`, the domains and `y ≤ x`. The first branch is in its scope,
uncited; `x < y` is not. -/
public theorem second_usable : secondLeaf.usable.map (·.origin) =
    [.domain, .domain, .domain, .hypothesis (some "Lower"), .condition 1 "2"] := by
  decide +kernel

example : secondLeaf.statement.facts.getLast?.map (·.origin) = some (.condition 1 "2") ∧
    secondLeaf.statement.facts.any (·.origin == .branch 1 "1") ∧
    !secondLeaf.statement.facts.any (·.origin == .condition 1 "1") := by
  decide +kernel

/-- `QED`: the domains and the two branches. Neither condition is a fact of its scope. -/
public theorem qed_usable : qedLeaf.usable.map (·.origin) =
    [.domain, .domain, .domain, .branch 1 "1", .branch 1 "2"] := by
  decide +kernel

example : !qedLeaf.statement.facts.any (fun fact => fact.origin matches .condition ..) := by
  decide +kernel

/-- Each branch is `P => G`, built by the kernel from the step's condition and the current
goal. -/
public theorem qed_branches : (qedLeaf.usable.drop 3).map (·.term) =
    [Steps.conditional firstCondition proof.statement.goal,
      Steps.conditional secondCondition proof.statement.goal] := by
  rfl

/-- Every leaf proves the theorem's goal. -/
example : firstLeaf.statement.goal = proof.statement.goal ∧
    secondLeaf.statement.goal = proof.statement.goal ∧
    qedLeaf.statement.goal = proof.statement.goal := ⟨rfl, rfl, rfl⟩

/-! ## Certificates, bound to each leaf's obligation -/

@[expose] public def firstAdmitted : Admitted := firstLeaf.admit.toOption.get (by decide +kernel)
@[expose] public def secondAdmitted : Admitted := secondLeaf.admit.toOption.get (by decide +kernel)
@[expose] public def qedAdmitted : Admitted := qedLeaf.admit.toOption.get (by decide +kernel)

public theorem first_admit : firstLeaf.admit = .ok firstAdmitted := Integer.Steps.Examples.ok_get _
public theorem second_admit : secondLeaf.admit = .ok secondAdmitted :=
  Integer.Steps.Examples.ok_get _
public theorem qed_admit : qedLeaf.admit = .ok qedAdmitted := Integer.Steps.Examples.ok_get _

/-- Variables `1`–`4` are `d ≤ 1`, `y < x + d`, `flag` and `x < y` (`P₁`); `5` names
`Gap!Upper`; the last clause is the negated goal. -/
public theorem first_cnf : firstAdmitted.encoding.cnf =
    [[1], [-5, 2, 3], [5, -2], [5, -3], [5], [4], [-3]] := by
  decide +kernel

/-- Variables `1`–`3` are `x < y`, `flag` and `y ≤ x` (`P₂`); `4` names `Gap!Lower`; the last
clause is the negated goal. -/
public theorem second_cnf : secondAdmitted.encoding.cnf =
    [[-4, 1, 2], [4, -1], [4, -2], [4], [3], [-2]] := by
  decide +kernel

/-- Variables `1`–`3` are `x < y`, `flag` and `y ≤ x`; `4` and `5` name the two branches; the
last clause is the negated goal. -/
public theorem qed_cnf : qedAdmitted.encoding.cnf =
    [[-4, -1, 2], [4, 1], [4, -2], [4], [-5, -3, 2], [5, 3], [5, -2], [5], [-2]] := by
  decide +kernel

/-- `¬(x < y) ∨ ¬(y < x + d) ∨ ¬(d ≤ 1)`. -/
@[expose] public def integral : Clause firstAdmitted.encoding.atoms :=
  [⟨⟨3, by decide +kernel⟩, false⟩, ⟨⟨1, by decide +kernel⟩, false⟩,
    ⟨⟨0, by decide +kernel⟩, false⟩]

/-- `¬(x < y) ∨ ¬(y ≤ x)`. -/
@[expose] public def disjoint : Clause secondAdmitted.encoding.atoms :=
  [⟨⟨0, by decide +kernel⟩, false⟩, ⟨⟨2, by decide +kernel⟩, false⟩]

/-- `x < y ∨ y ≤ x`: the cases are exhaustive. -/
@[expose] public def exhaustive : Clause qedAdmitted.encoding.atoms :=
  [⟨⟨0, by decide +kernel⟩, true⟩, ⟨⟨2, by decide +kernel⟩, true⟩]

/-- Farkas weights for `x - y ≤ -1` and `y - x ≤ 0`. -/
@[expose] public def pairWeights : Arith.Certificate := .farkas [1, 1]

public theorem integral_checks :
    Arith.checkClause leafKey _ integral Integer.Steps.Examples.integralWeights = true := by
  decide +kernel

public theorem disjoint_checks : Arith.checkClause leafKey _ disjoint pairWeights = true := by
  decide +kernel

public theorem exhaustive_checks : Arith.checkClause leafKey _ exhaustive pairWeights = true := by
  decide +kernel

@[expose] public def firstCertificate : Certificate firstLeaf := .ofAdmit first_admit [integral]
@[expose] public def secondCertificate : Certificate secondLeaf := .ofAdmit second_admit [disjoint]
@[expose] public def qedCertificate : Certificate qedLeaf := .ofAdmit qed_admit [exhaustive]

/-- `¬flag` (7) and `Gap!Upper` (5, 2) give `y < x + d`; `P₁` (6) and `d ≤ 1` (1) are units;
the lemma (8) is then falsified. -/
@[expose] public def firstRefutation : List Silmaril.Logic.SAT.LRAT.Step := [.add 9 [] [7, 5, 2, 6, 1, 8]]

/-- `¬flag` (6) and `Gap!Lower` (4, 1) give `x < y`; `P₂` (5) is a unit; the lemma (7) is then
falsified. -/
@[expose] public def secondRefutation : List Silmaril.Logic.SAT.LRAT.Step := [.add 8 [] [6, 4, 1, 5, 7]]

/-- `¬flag` (9) and the first branch (4, 1) give `¬(x < y)`; the second branch (8, 5) gives
`¬(y ≤ x)`; the exhaustiveness lemma (10) is then falsified. -/
@[expose] public def qedRefutation : List Silmaril.Logic.SAT.LRAT.Step := [.add 11 [] [9, 4, 1, 8, 5, 10]]

public theorem first_refutation_checks :
    LRAT.check firstCertificate.input.cnf firstRefutation = true := by decide +kernel

public theorem second_refutation_checks :
    LRAT.check secondCertificate.input.cnf secondRefutation = true := by decide +kernel

public theorem qed_refutation_checks :
    LRAT.check qedCertificate.input.cnf qedRefutation = true := by decide +kernel

/-- `<1>1`'s proof: its usable facts and `x < y` entail `flag`. -/
public theorem first_valid (policy : Policy.{u}) : firstLeaf.Valid policy :=
  firstCertificate.valid_of_lrat
    (fun _ hC => ⟨Integer.Steps.Examples.integralWeights,
      (List.mem_singleton.mp hC) ▸ integral_checks⟩)
    firstRefutation first_refutation_checks policy

/-- `<1>2`'s proof: `Gap!Lower` and `y ≤ x` entail `flag`. -/
public theorem second_valid (policy : Policy.{u}) : secondLeaf.Valid policy :=
  secondCertificate.valid_of_lrat
    (fun _ hC => ⟨pairWeights, (List.mem_singleton.mp hC) ▸ disjoint_checks⟩)
    secondRefutation second_refutation_checks policy

/-- `QED`: the two branches entail `flag`, because the cases are exhaustive. -/
public theorem qed_valid (policy : Policy.{u}) : qedLeaf.Valid policy :=
  qedCertificate.valid_of_lrat
    (fun _ hC => ⟨pairWeights, (List.mem_singleton.mp hC) ▸ exhaustive_checks⟩)
    qedRefutation qed_refutation_checks policy

/-- The parsed theorem, by the `CASE` cut from the three certified leaves. -/
public theorem gap (policy : Policy.{u}) : proof.Valid policy :=
  Steps.Proof.valid_of_leaves fun leaf member => by
    rw [leaves_eq] at member
    rcases List.mem_cons.mp member with rfl | member
    · exact first_valid policy
    rcases List.mem_cons.mp member with rfl | member
    · exact second_valid policy
    rcases List.mem_singleton.mp member with rfl
    exact qed_valid policy

/-- The same, from the leaf judgments and the two cuts alone. -/
example (policy : Policy.{u}) : proof.statement.obligation.Valid policy :=
  Steps.Statement.valid_of_caseOf (ByOnly.valid_statement (first_valid policy))
    (Steps.Statement.valid_of_caseOf (ByOnly.valid_statement (second_valid policy))
      (ByOnly.valid_statement (qed_valid policy)))

/-! ## The same theorem by disjunction elimination

`Steps.Statement.valid_of_cases` takes the two branches and a separate closing obligation,
`x < y \/ y <= x` under the theorem's context. The first branch is `<1>1`'s leaf. The second
is `<1>2`'s leaf over the theorem's context, without the first branch, which it does not
cite: the obligation is the same. The closing leaf cites nothing; its usable facts are the
domains. -/

/-- `<1>2`'s leaf in the theorem's context. -/
@[expose] public def secondCase : ByOnly :=
  ⟨Steps.supposing proof.statement 1 "2" secondCondition,
    [.condition 1 "2", .hypothesis "Gap" "Lower"]⟩

public theorem second_case_obligation : secondCase.obligation = secondLeaf.obligation := by
  rfl

/-- The closing obligation: `x < y \/ y <= x`, from the domains. -/
@[expose] public def closing : ByOnly :=
  ⟨Steps.asserting proof.statement (.logic .or firstCondition secondCondition), []⟩

example : closing.usable.map (·.origin) = [.domain, .domain, .domain] := by decide +kernel

@[expose] public def secondCaseAdmitted : Admitted :=
  secondCase.admit.toOption.get (by decide +kernel)
@[expose] public def closingAdmitted : Admitted := closing.admit.toOption.get (by decide +kernel)

public theorem second_case_admit : secondCase.admit = .ok secondCaseAdmitted :=
  Integer.Steps.Examples.ok_get _
public theorem closing_admit : closing.admit = .ok closingAdmitted :=
  Integer.Steps.Examples.ok_get _

public theorem second_case_cnf : secondCaseAdmitted.encoding.cnf = secondAdmitted.encoding.cnf := by
  decide +kernel

/-- Variables `1` and `2` are `x < y` and `y ≤ x`; `3` names the disjunction, and the last
clause is its negation. -/
public theorem closing_cnf : closingAdmitted.encoding.cnf = [[-3, 1, 2], [3, -1], [3, -2], [-3]] := by
  decide +kernel

/-- The same lemma `¬(x < y) ∨ ¬(y ≤ x)` over the same atoms. -/
@[expose] public def secondCaseDisjoint : Clause secondCaseAdmitted.encoding.atoms :=
  [⟨⟨0, by decide +kernel⟩, false⟩, ⟨⟨2, by decide +kernel⟩, false⟩]

/-- `x < y ∨ y ≤ x`, over the closing leaf's atoms. -/
@[expose] public def closingExhaustive : Clause closingAdmitted.encoding.atoms :=
  [⟨⟨0, by decide +kernel⟩, true⟩, ⟨⟨1, by decide +kernel⟩, true⟩]

public theorem second_case_disjoint_checks :
    Arith.checkClause leafKey _ secondCaseDisjoint pairWeights = true := by decide +kernel

public theorem closing_exhaustive_checks :
    Arith.checkClause leafKey _ closingExhaustive pairWeights = true := by decide +kernel

@[expose] public def secondCaseCertificate : Certificate secondCase :=
  .ofAdmit second_case_admit [secondCaseDisjoint]
@[expose] public def closingCertificate : Certificate closing :=
  .ofAdmit closing_admit [closingExhaustive]

/-- `¬(x < y \/ y <= x)` (4) gives `¬(x < y)` (2) and `¬(y ≤ x)` (3); the lemma (5) is then
falsified. -/
@[expose] public def closingRefutation : List Silmaril.Logic.SAT.LRAT.Step :=
  [.add 6 [] [4, 2, 3, 5]]

public theorem second_case_refutation_checks :
    LRAT.check secondCaseCertificate.input.cnf secondRefutation = true := by decide +kernel

public theorem closing_refutation_checks :
    LRAT.check closingCertificate.input.cnf closingRefutation = true := by decide +kernel

public theorem second_case_valid (policy : Policy.{u}) : secondCase.Valid policy :=
  secondCaseCertificate.valid_of_lrat
    (fun _ hC => ⟨pairWeights, (List.mem_singleton.mp hC) ▸ second_case_disjoint_checks⟩)
    secondRefutation second_case_refutation_checks policy

/-- The closing evidence: the cases cover every valuation of the theorem's context. -/
public theorem closing_valid (policy : Policy.{u}) : closing.Valid policy :=
  closingCertificate.valid_of_lrat
    (fun _ hC => ⟨pairWeights, (List.mem_singleton.mp hC) ▸ closing_exhaustive_checks⟩)
    closingRefutation closing_refutation_checks policy

/-- `<1>1`'s leaf is the first case of `valid_of_cases`. -/
public theorem first_statement :
    firstLeaf.statement = Steps.supposing proof.statement 1 "1" firstCondition := by
  rfl

/-- The theorem by disjunction elimination, from two branch certificates and a separate
exhaustiveness certificate. -/
public theorem gap_by_cases (policy : Policy.{u}) : proof.Valid policy :=
  Steps.Statement.valid_of_cases first_decided second_decided
    (first_statement ▸ ByOnly.valid_statement (first_valid policy))
    (ByOnly.valid_statement (second_case_valid policy))
    (ByOnly.valid_statement (closing_valid policy))

/-! ## Controls: the default and `BY ONLY` -/

/-- `LeafPolicy.sequent` gives the same obligations as the default: every leaf is `BY ONLY`. -/
example : (Profile.toProofWith .sequent resolved).toOption.map (·.leaves.map (·.obligation)) =
    some (proof.leaves.map (·.obligation)) := by
  rfl

/-! ## Controls: uncovered cases -/

/-- `QED BY ONLY <1>1`: the second branch is dropped. The leaf is invalid
(`x = y = 0, flag = FALSE`), and the `QED` certificate is not bound to it. -/
@[expose] public def uncovered : Steps.Proof :=
  (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withCases [("QED BY ONLY <1>1, <1>2", "QED BY ONLY <1>1")])))).toOption.get
    (by decide +kernel)

example : (uncovered.leaves[2]?).map (·.usable.map (·.origin)) =
    some [.domain, .domain, .domain, .branch 1 "1"] := by decide +kernel

public theorem uncovered_unbound :
    (uncovered.leaves[2]?).map (·.obligation) ≠ some (.ok qedCertificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

/-- `CASE y < x`: `x = y` is in neither case. Each branch is still valid, but `QED` is not
(`x = y = 0, flag = FALSE`), and the `QED` certificate is not bound to it. -/
@[expose] public def gapped : Steps.Proof :=
  (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withCases [("CASE y <= x", "CASE y < x")])))).toOption.get (by decide +kernel)

public theorem gapped_qed_unbound :
    (gapped.leaves[2]?).map (·.obligation) ≠ some (.ok qedCertificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

/-! ## Controls: incomplete branches -/

example : refusal (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withCases [("  BY ONLY <1>2, Gap!Lower\n", "  OMITTED\n")]))) = some (.status .omitted) := by
  decide +kernel
example : refusal (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withCases [("  BY ONLY <1>2, Gap!Lower\n", "")]))) = some (.status .missing) := by
  decide +kernel
example : refusal (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withCases [("  BY ONLY <1>2, Gap!Lower\n", "  OBVIOUS\n")]))) = some (.status .obvious) := by
  decide +kernel
example : refusal (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withCases [("  BY ONLY <1>1, Gap!Upper, Width, Small\n", "  OMITTED\n")]))) =
    some (.status .omitted) := by
  decide +kernel
example : refusal (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withCases [("QED BY ONLY <1>1, <1>2", "QED OMITTED")]))) = some (.status .omitted) := by
  decide +kernel
example : refusal (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withCases [("QED BY ONLY <1>1, <1>2", "QED OBVIOUS")]))) = some (.status .obvious) := by
  decide +kernel

/-! ## Controls: a changed guard and a changed conclusion -/

/-- `CASE x <= y` in place of `CASE x < y`: `<1>1`'s leaf is invalid (`x = y = 0, d = 1,
flag = FALSE`), and `QED` changes too; neither certificate is bound. -/
@[expose] public def guard : Steps.Proof :=
  (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withCases [("CASE x < y", "CASE x <= y")])))).toOption.get (by decide +kernel)

public theorem guard_branch_unbound :
    (guard.leaves[0]?).map (·.obligation) ≠ some (.ok firstCertificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

public theorem guard_qed_unbound :
    (guard.leaves[2]?).map (·.obligation) ≠ some (.ok qedCertificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

/-- The cases inside the proof of a step `<1>1. flag \/ x = y`: they prove the step's formula,
and their branches conclude it, not the theorem's goal. -/
@[expose] public def conclusion : Steps.Proof :=
  (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withProof ("<1>1. flag \\/ x = y\n" ++
      "  <2>1. CASE x < y\n    BY ONLY <2>1, Gap!Upper, Width, Small\n" ++
      "  <2>2. CASE y <= x\n    BY ONLY <2>2, Gap!Lower\n" ++
      "  <2> QED BY ONLY <2>1, <2>2\n<1> QED BY ONLY <1>1, Gap!Lower") [])))).toOption.get
    (by decide +kernel)

/-- The step's formula. -/
@[expose] public def stepFormula : Term :=
  match conclusion.tree with
  | .step _ _ formula _ _ => formula
  | _ => .boolean false

example : conclusion.leaves.map (·.usable.map (·.origin)) =
    [[.assumption (some "Width"), .assumption (some "Small"), .domain, .domain, .domain,
        .hypothesis (some "Upper"), .condition 2 "1"],
      [.domain, .domain, .domain, .hypothesis (some "Lower"), .condition 2 "2"],
      [.domain, .domain, .domain, .branch 2 "1", .branch 2 "2"],
      [.domain, .domain, .domain, .hypothesis (some "Lower"), .step 1 "1"]] := by
  decide +kernel

public theorem conclusion_branches : ((conclusion.leaves[2]?).map
      fun leaf => (leaf.statement.goal, (leaf.usable.drop 3).map (·.term))) =
    some (stepFormula, [Steps.conditional firstCondition stepFormula,
      Steps.conditional secondCondition stepFormula]) := by
  rfl

public theorem conclusion_branch_unbound :
    (conclusion.leaves[0]?).map (·.obligation) ≠
      some (.ok firstCertificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

public theorem conclusion_qed_unbound :
    (conclusion.leaves[2]?).map (·.obligation) ≠
      some (.ok qedCertificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

/-- The conditions and branches of the inner cases are not facts of the enclosing `QED`. -/
example : (conclusion.leaves[3]?).map (fun leaf => leaf.statement.facts.any fun fact =>
    fact.origin matches .condition .. || fact.origin matches .branch ..) = some false := by
  decide +kernel

/-! ## Controls: the condition does not leak -/

/-- `<1>1`'s proof without citing `<1>1`: `x < y` is dropped. The leaf is invalid
(`x = 1, y = 0, d = 1, flag = FALSE`), and the certificate is not bound to it. -/
@[expose] public def dropped : Steps.Proof :=
  (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withCases [("BY ONLY <1>1, Gap!Upper", "BY ONLY Gap!Upper")])))).toOption.get
    (by decide +kernel)

example : (dropped.leaves[0]?).map (·.usable.map (·.origin)) =
    some [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain, .domain,
      .hypothesis (some "Upper")] := by decide +kernel

public theorem dropped_unbound :
    (dropped.leaves[0]?).map (·.obligation) ≠ some (.ok firstCertificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

/-- Plain `BY` in a branch's proof is refused by the default and by `LeafPolicy.sequent`: the
condition must be cited, so no policy reads a context fact here. -/
example : refusal (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withCases [("BY ONLY <1>1, Gap!Upper", "BY <1>1, Gap!Upper")]))) =
    some (.status (.byFacts false [.caseCondition 14, .hypothesis "Upper", .assumption 1,
      .assumption 2])) := by
  decide +kernel
example : refusalWith .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withCases [("BY ONLY <1>1, Gap!Upper", "BY <1>1, Gap!Upper")]))) =
    some (.status (.byFacts false [.caseCondition 14, .hypothesis "Upper", .assumption 1,
      .assumption 2])) := by
  decide +kernel

/-- In `<1>2`'s proof, `<1>1` names the first branch, not `x < y`. -/
@[expose] public def crossed : Steps.Proof :=
  (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withCases [("BY ONLY <1>2, Gap!Lower", "BY ONLY <1>2, <1>1, Gap!Lower")])))).toOption.get
    (by decide +kernel)

example : (crossed.leaves[1]?).map (·.usable.map (·.origin)) =
    some [.domain, .domain, .domain, .hypothesis (some "Lower"), .branch 1 "1",
      .condition 1 "2"] := by decide +kernel

/-- A step inside `<1>1`'s proof cites `x < y` through `<1>1`; the step's own leaf proves
`flag` the same way. -/
@[expose] public def inner : Steps.Proof :=
  (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withCases [("  BY ONLY <1>1, Gap!Upper, Width, Small\n",
      "  <2>1. flag\n    BY ONLY <1>1, Gap!Upper, Width, Small\n  <2> QED BY ONLY <2>1\n")]))))
    |>.toOption.get (by decide +kernel)

example : (inner.leaves.take 2).map (·.usable.map (·.origin)) =
    [[.assumption (some "Width"), .assumption (some "Small"), .domain, .domain, .domain,
        .hypothesis (some "Upper"), .condition 1 "1"],
      [.domain, .domain, .domain, .step 2 "1"]] := by
  decide +kernel

example : (inner.leaves[0]?).map (·.obligation) = some firstLeaf.obligation := by rfl

/-! ## Controls: binding -/

/-- A citation of a later step is out of scope. -/
example : (by_elab (Integer.Steps.Examples.refusedEdits Integer.Leaf.Examples.source
    (withCases [("BY ONLY <1>1, Gap!Upper", "BY ONLY <1>2, Gap!Upper")])) : String) =
    "stepNotInScope <1>2" := rfl

/-- An unnamed `CASE` is refused by the projection. -/
example : (by_elab (Integer.Steps.Examples.refusedEdits Integer.Leaf.Examples.source
    (withCases [("<1>2. CASE", "<1> CASE")])) : String) = "unsupportedCase 4" := rfl

/-- `DEF` is refused. -/
example : (by_elab (Integer.PlainSuffices.Examples.refusedKind Integer.Leaf.Examples.source
    (withCases [("BY ONLY <1>2, Gap!Lower", "BY ONLY <1>2, Gap!Lower DEF Width")])) : String) =
    "definitionNotInScope Width" := rfl

/-- A condition outside the typed fragment is not decided, so its branch is not the reading
of the judgment: refused. -/
example : refusal (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withCases [("CASE y <= x", "CASE x * y < 3")]))) = some .premise := by
  decide +kernel

end Silmaril.ProofFormats.TLA.Integer.Case.Examples
