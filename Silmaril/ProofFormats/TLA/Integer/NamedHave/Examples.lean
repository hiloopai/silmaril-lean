module

public import Silmaril.ProofFormats.TLA.Integer.Have.Examples
public meta import Silmaril.ProofFormats.TLA.Integer.Have.Examples
import Silmaril.Logic.LinArith.Integer.Thms
import Silmaril.Logic.SAT.LRAT.Thms
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
public meta import Lean

/-! # A named `<n>l. HAVE F` with the reference's exact obligation, through the profiled front end

The theorem `Gap` of `Integer.Leaf.Examples`, whose goal is `flag`, with this proof in place
of its leaf:

```
<1>1. x < y => flag
  <2>h. HAVE x + 1 <= y
  <2> QED BY ONLY <2>h, Gap!Upper, Width, Small
<1> QED BY ONLY <1>1, Gap!Lower
```

TLA+2 §7.5.4, §7.6.2 and tlapm at the pinned commit (`Proof.Simplify`, `Have`;
`Proof.Gen.prove_assertion`) read the named step as follows:

* **The goal.** As for an unnamed `HAVE`, the current goal must be written `H => G`: here, in
  the proof of `<1>1`, `H` is `x < y` and `G` is `flag`.
* **The step.** tlapm rewrites it to `SUFFICES ASSUME F PROVE G` numbered `<2>h`, with the
  proof `BY ONLY` the step's own sequent. That is the obligation `(F => G) => (H => G)`: the
  current goal, with the sequent and the declaration domains as its only facts.
* **After the step.** The goal is `G`. The step is named, so `prove_assertion ~suffices:true`
  makes `F` hidden: only a citation of `<2>h` uses it (TLA+2 §7.6.2: after a `SUFFICES` step
  its name denotes its assumption). `H` is a fact nowhere.

The client reads exactly that (`Steps.Tree.namedHave`), not the unnamed step's stronger cut:

* the implicit proof is the front end's generated leaf `BY ONLY <2>h`, where `<2>h` cites the
  sequent `F => G`, built by the kernel from `F` and the current goal's `G`, where `F` is
  decided (`Steps.sequencing`); it proves the current goal `H => G`;
* the rest of the block proves `G` with `F` as an `Origin.step 2 "h"` fact, which only `<2>h`
  cites (`Steps.naming`);
* the cut is the unnamed `SUFFICES ASSUME F PROVE G` cut, since both obligations are those of
  that step up to the facts' origins (`Steps.sequencing_obligation`,
  `Steps.naming_obligation`, `Steps.Statement.valid_of_namedHave`).

Every leaf is a `BY ONLY` leaf, so the default policy reads the proof. Each needs its own
evidence: the implicit proof needs integrality (`x < y` and `~(x + 1 <= y)` cannot both hold),
`<2> QED` needs `F`, and `<1> QED` needs `<1>1`. The two later leaves have the obligations of
the unnamed proof's (`Have.Examples`), so their evidence is reusable as is.

**A discriminating proof** (`exact`). With `<2>h. HAVE x + 1 <= y /\ ~flag`, the exact
obligation holds: from `x < y` and `~flag`, the sequent gives `~(x + 1 <= y) \/ ~~flag`, so
`~(x + 1 <= y)`, which integrality refutes. The rest of the block proves `flag` from `F`,
`Gap!Upper`, `Width` and `Small`. The unnamed step's stronger cut would instead have to prove
`F` from `H` alone, which fails (`x = 0, y = 1, flag = TRUE`): the unnamed form of the same
proof gives that obligation (`stronger_justification`), and the exact certificate is not
bound to it.

Controls:

* **Labels.** Renaming the step and its citation gives the same obligations; citing the old
  label, a label before the step or the step from the enclosing block is refused
  (`stepNotInScope`), and a label reused in the block is refused (`duplicateStepLabel`).
* **Wrong citations and `ONLY`.** Without `<2>h`, `ONLY` drops `F`; citing `Gap!Lower`
  instead also changes the obligation. Neither certificate is bound.
* **`H` and plain `BY`.** `H` is a fact of no leaf. A plain `<2> QED`, citing `<2>h` or not, is
  read by none of the policies `byOnly`, `sufficient`, `sequent` and `had`: the step adds no fact
  that plain `BY` uses. The opt-in `LeafPolicy.namedHad` reads it (`NamedHave.Plain.Examples`).
* **`USE` and `HIDE`.** `USE <2>h` with `ONLY` is dropped; `HIDE <2>h` gives back the same
  proof; under those policies plain `BY` after `USE <2>h` is refused, not weakened.
* **Nested leakage.** `F` is not a fact of `<1> QED`, and `<1> QED` cannot cite `<2>h`. A
  later step and its nested proof cite `<2>h`; a `QED` that cites only that step does not see
  `F`.
* **Changed goals.** A `HAVE` on a goal not written `H => G` is refused (`unsupportedHave`);
  `<1>1. x <= y => flag` and `HAVE x + 2 <= y` change the bound obligations. An `F` outside the
  typed fragment is refused (`Error.premise`); an `H` outside it is not, but the implicit
  proof's obligation then has no typed encoding.
* **Rejected evidence.** The unnamed proof's implicit-proof certificate is not bound to this
  one, a refutation without the integer lemma is rejected, and an `OMITTED`, missing or
  `OBVIOUS` continuation is refused (`Error.status`).
-/

namespace Silmaril.ProofFormats.TLA.Integer.NamedHave.Examples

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

/-- The proof of `Gap` with a named `HAVE` in the proof of `<1>1`. -/
public def namedProof : String :=
  "<1>1. x < y => flag\n  <2>h. HAVE x + 1 <= y\n" ++
  "  <2> QED BY ONLY <2>h, Gap!Upper, Width, Small\n<1> QED BY ONLY <1>1, Gap!Lower"

/-- Replace `Gap`'s leaf proof with `namedProof`, then apply `edits`. -/
public def withNamed (edits : List (String × String)) : List (String × String) :=
  withProof namedProof edits

/-- The discriminating `HAVE`. -/
public def withExact (edits : List (String × String)) : List (String × String) :=
  withNamed (("HAVE x + 1 <= y", "HAVE x + 1 <= y /\\ ~flag") :: edits)

end

set_option maxRecDepth 8192

/-! ## The proof as the shared front end resolves it -/

@[expose] public def resolved : Profile.ResolvedProof :=
  by_elab (quoteResolved Integer.Leaf.Examples.source (withNamed []))

/-- The implicit proof is `BY ONLY <2>h`, with the domains; `<2> QED` cites `<2>h`, which is `F`
there; `<1> QED` sees neither. -/
example : (match resolved.proof with
    | .step name _ (.namedHave named unit _ _ _ (.leaf justStatus justUsable)
          (.leaf contStatus contUsable)) (.leaf qedStatus qedUsable) =>
      some (name.level == 1 && name.label == "1" && named.level == 2 && named.label == "h" &&
        unit == 16 &&
        justStatus == .byFacts true [.step ⟨2, "h"⟩] &&
        justUsable == [.step ⟨2, "h"⟩, .domain 5, .domain 7, .domain 9] &&
        contStatus ==
          .byFacts true [.step ⟨2, "h"⟩, .hypothesis "Upper", .assumption 1, .assumption 2] &&
        !contUsable.contains (.had unit) && !contUsable.contains (.antecedent unit) &&
        qedStatus == .byFacts true [.step ⟨1, "1"⟩, .hypothesis "Lower"] &&
        !qedUsable.contains (.step ⟨2, "h"⟩))
    | _ => none) = some true := by
  decide +kernel

/-- The typed proof, under the default policy: every leaf is `BY ONLY`. -/
@[expose] public def proof : Steps.Proof :=
  (Profile.toProof resolved).toOption.get (by decide +kernel)

public theorem same_statement : proof.statement = Integer.Leaf.Examples.leaf.statement := by rfl

/-- The step's formula `x < y => flag`, and the `HAVE` formula `x + 1 <= y`, as lowered by the
front end. -/
@[expose] public def stepFormula : Term :=
  match proof.tree with
  | .step _ _ formula _ _ => formula
  | _ => .boolean false

@[expose] public def fact : Term :=
  match proof.tree with
  | .step _ _ _ (.namedHave _ _ fact _ _) _ => fact
  | _ => .boolean false

/-- The statement the proof of `<1>1` proves. -/
@[expose] public def stepStatement : Statement := Steps.asserting proof.statement stepFormula

/-- `H` and `G`, the sides of the step's goal. -/
@[expose] public def antecedent : Term :=
  match stepStatement.goal with
  | .logic .implies premise _ => premise
  | _ => .boolean false
@[expose] public def conclusion : Term := (Steps.consequent stepStatement).getD (.boolean false)

public theorem consequent_eq : Steps.consequent stepStatement = some conclusion := by rfl

public theorem step_goal : stepStatement.goal = Steps.conditional antecedent conclusion := by rfl

/-- `F` is decided over the context before the step, so the sequent is a fact. -/
public theorem fact_decided : Steps.decides stepStatement fact = true := by decide +kernel

/-- `G` is the theorem's goal. -/
example : conclusion = proof.statement.goal := by rfl

example : proof.scoped.length = 3 := by decide +kernel

@[expose] public def justificationLeaf : Scoped := proof.scoped[0]'(by decide +kernel)
@[expose] public def continuationLeaf : Scoped := proof.scoped[1]'(by decide +kernel)
@[expose] public def qedLeaf : Scoped := proof.scoped[2]'(by decide +kernel)

public theorem scoped_eq : proof.scoped = [justificationLeaf, continuationLeaf, qedLeaf] := by rfl

example :
    justificationLeaf.only = true ∧ continuationLeaf.only = true ∧ qedLeaf.only = true := by
  decide +kernel

/-- The implicit proof: the three `NEW` domains and the sequent, by the step's name. Not `H`,
`Gap!Lower`, `Gap!Upper`, `Noise`, the unlabelled hypothesis or any assumption. -/
public theorem justification_usable : justificationLeaf.usable.map (·.origin) =
    [.domain, .domain, .domain, .step 2 "h"] ∧
    justificationLeaf.citations = [.step 2 "h"] := by
  decide +kernel

/-- It proves the current goal `H => G` from the sequent `F => G`: the reference's obligation
`(F => G) => (H => G)`. -/
public theorem justification_statement :
    justificationLeaf.statement = Steps.sequencing stepStatement 2 "h" fact ∧
    justificationLeaf.usable.getLast?.map (·.term) = some (Steps.conditional fact conclusion) ∧
    justificationLeaf.statement.goal = Steps.conditional antecedent conclusion :=
  ⟨rfl, rfl, rfl⟩

/-- The continuation: its citations, the domains and `F`, by the step's name. -/
public theorem continuation_usable : continuationLeaf.usable.map (·.origin) =
    [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain, .domain,
      .hypothesis (some "Upper"), .step 2 "h"] ∧
    continuationLeaf.citations =
      [.step 2 "h", .hypothesis "Gap" "Upper", .assumption "Width", .assumption "Small"] := by
  decide +kernel

/-- It proves `G` from `F`. -/
public theorem continuation_statement :
    continuationLeaf.statement = Steps.naming stepStatement 2 "h" fact ∧
    continuationLeaf.usable.getLast?.map (·.term) = some fact ∧
    continuationLeaf.statement.goal = conclusion := ⟨rfl, rfl, rfl⟩

/-- `H` is a fact of no leaf: each leaf's facts are the theorem's context and the steps in its
scope, and none has an `.antecedent` or `.had` origin. -/
example : proof.scoped.map (fun leaf =>
    (leaf.statement.facts.drop proof.statement.facts.length).map (·.origin)) =
    [[.step 2 "h"], [.step 2 "h"], [.step 1 "1"]] := by
  decide +kernel

/-- `<1> QED`: `<1>1`, `Gap!Lower` and the domains. -/
public theorem qed_usable : qedLeaf.usable.map (·.origin) =
    [.domain, .domain, .domain, .hypothesis (some "Lower"), .step 1 "1"] := by
  decide +kernel

/-- `F` and the sequent are not facts of `<1> QED`'s scope. -/
example : !qedLeaf.statement.facts.any (·.origin == .step 2 "h") := by decide +kernel

/-- The later leaves have the obligations of the unnamed proof's: only the origin of `F`
differs, which the obligation does not record. Their evidence is reusable. -/
public theorem continuation_obligation :
    continuationLeaf.obligation = Have.Examples.continuationLeaf.obligation := by rfl
public theorem qed_obligation : qedLeaf.obligation = Have.Examples.qedLeaf.obligation := by rfl

/-! ## Certificates, bound to each leaf's obligation -/

@[expose] public def justificationAdmitted : Admitted :=
  justificationLeaf.admit.toOption.get (by decide +kernel)
@[expose] public def continuationAdmitted : Admitted :=
  continuationLeaf.admit.toOption.get (by decide +kernel)
@[expose] public def qedAdmitted : Admitted := qedLeaf.admit.toOption.get (by decide +kernel)

public theorem justification_admit : justificationLeaf.admit = .ok justificationAdmitted :=
  Integer.Steps.Examples.ok_get _
public theorem continuation_admit : continuationLeaf.admit = .ok continuationAdmitted :=
  Integer.Steps.Examples.ok_get _
public theorem qed_admit : qedLeaf.admit = .ok qedAdmitted := Integer.Steps.Examples.ok_get _

/-- Variables `1`–`3` are `x + 1 ≤ y` (`F`), `flag` (`G`) and `x < y` (`H`); `4` names the
sequent `F => G` and `5` the goal `H => G`, whose negation is the last clause. -/
public theorem justification_cnf : justificationAdmitted.encoding.cnf =
    [[-4, -1, 2], [4, 1], [4, -2], [4], [-5, -3, 2], [5, 3], [5, -2], [-5]] := by
  decide +kernel

public theorem continuation_cnf :
    continuationAdmitted.encoding.cnf = Have.Examples.continuationAdmitted.encoding.cnf := by
  decide +kernel

public theorem qed_cnf : qedAdmitted.encoding.cnf = Have.Examples.qedAdmitted.encoding.cnf := by
  decide +kernel

/-- `¬(x < y) ∨ x + 1 ≤ y`. -/
@[expose] public def successor : Clause justificationAdmitted.encoding.atoms :=
  [⟨⟨2, by decide +kernel⟩, false⟩, ⟨⟨0, by decide +kernel⟩, true⟩]

/-- `¬(x + 1 ≤ y) ∨ ¬(y < x + d) ∨ ¬(d ≤ 1)`. -/
@[expose] public def integral : Clause continuationAdmitted.encoding.atoms :=
  [⟨⟨3, by decide +kernel⟩, false⟩, ⟨⟨1, by decide +kernel⟩, false⟩,
    ⟨⟨0, by decide +kernel⟩, false⟩]

public theorem successor_checks :
    Arith.checkClause leafKey _ successor Integer.Steps.Examples.successorWeights = true := by
  decide +kernel

public theorem integral_checks :
    Arith.checkClause leafKey _ integral Integer.Steps.Examples.integralWeights = true := by
  decide +kernel

@[expose] public def justificationCertificate : Scoped.Certificate justificationLeaf :=
  .ofAdmit justification_admit [successor]
@[expose] public def continuationCertificate : Scoped.Certificate continuationLeaf :=
  .ofAdmit continuation_admit [integral]
@[expose] public def qedCertificate : Scoped.Certificate qedLeaf := .ofAdmit qed_admit []

/-- `¬(H => G)` (8) gives `H` (6) and `¬G` (7); the sequent (4, 1) then gives `¬F`, and the
lemma (9) is falsified. -/
@[expose] public def justificationRefutation : List Silmaril.Logic.SAT.LRAT.Step :=
  [.add 10 [] [8, 6, 7, 4, 1, 9]]

@[expose] public def continuationRefutation : List Silmaril.Logic.SAT.LRAT.Step :=
  Have.Examples.continuationRefutation

@[expose] public def qedRefutation : List Silmaril.Logic.SAT.LRAT.Step :=
  Have.Examples.qedRefutation

public theorem justification_refutation_checks :
    LRAT.check justificationCertificate.input.cnf justificationRefutation = true := by
  decide +kernel

public theorem continuation_refutation_checks :
    LRAT.check continuationCertificate.input.cnf continuationRefutation = true := by
  decide +kernel

public theorem qed_refutation_checks :
    LRAT.check qedCertificate.input.cnf qedRefutation = true := by
  decide +kernel

/-- The implicit proof: the domains and `F => G` entail `H => G`. -/
public theorem justification_valid (policy : Policy.{u}) : justificationLeaf.Valid policy :=
  justificationCertificate.valid_of_lrat
    (fun _ hC => ⟨Integer.Steps.Examples.successorWeights,
      (List.mem_singleton.mp hC) ▸ successor_checks⟩)
    justificationRefutation justification_refutation_checks policy

/-- The continuation: its citations, the domains and `F` entail `flag`. -/
public theorem continuation_valid (policy : Policy.{u}) : continuationLeaf.Valid policy :=
  continuationCertificate.valid_of_lrat
    (fun _ hC => ⟨Integer.Steps.Examples.integralWeights,
      (List.mem_singleton.mp hC) ▸ integral_checks⟩)
    continuationRefutation continuation_refutation_checks policy

/-- `<1> QED`: `<1>1` and `Gap!Lower` entail `flag`. -/
public theorem qed_valid (policy : Policy.{u}) : qedLeaf.Valid policy :=
  qedCertificate.valid_of_lrat (fun _ hC => nomatch hC) qedRefutation qed_refutation_checks
    policy

/-- `x < y => flag`, under the theorem's context, by the named `HAVE` cut from the two
certified parts. -/
public theorem implication_valid (policy : Policy.{u}) : stepStatement.obligation.Valid policy :=
  Steps.Statement.valid_of_namedHave
    (justification_statement.1 ▸ Scoped.valid_statement (justification_valid policy))
    (continuation_statement.1 ▸ Scoped.valid_statement (continuation_valid policy))

/-- The same, read as the `SUFFICES ASSUME F PROVE G` cut on the same two obligations. -/
example (policy : Policy.{u}) : stepStatement.obligation.Valid policy :=
  Steps.Statement.valid_of_sufficesSequent (premise := fact) (conclusion := conclusion)
    (Steps.sequencing_obligation (level := 2) (label := "h") consequent_eq ▸
      justification_statement.1 ▸ Scoped.valid_statement (justification_valid policy))
    (Steps.naming_obligation (level := 2) (label := "h") consequent_eq ▸
      continuation_statement.1 ▸ Scoped.valid_statement (continuation_valid policy))

/-- Evidence for each leaf, bound to its own obligation. -/
@[expose] public noncomputable def evidence :
    ∀ leaf ∈ proof.scoped, Steps.ScopedEvidence leaf := by
  intro leaf member
  rw [scoped_eq] at member
  by_cases first : leaf = justificationLeaf
  · subst first
    exact ⟨justificationCertificate,
      fun _ hC => ⟨Integer.Steps.Examples.successorWeights,
        (List.mem_singleton.mp hC) ▸ successor_checks⟩,
      justificationRefutation, justification_refutation_checks⟩
  by_cases second : leaf = continuationLeaf
  · subst second
    exact ⟨continuationCertificate,
      fun _ hC => ⟨Integer.Steps.Examples.integralWeights,
        (List.mem_singleton.mp hC) ▸ integral_checks⟩,
      continuationRefutation, continuation_refutation_checks⟩
  have : leaf = qedLeaf := by
    rcases List.mem_cons.mp member with rfl | member
    · exact absurd rfl first
    rcases List.mem_cons.mp member with rfl | member
    · exact absurd rfl second
    exact List.mem_singleton.mp member
  subst this
  exact ⟨qedCertificate, (fun _ hC => nomatch hC), qedRefutation, qed_refutation_checks⟩

/-- The parsed theorem, by the step and named `HAVE` cuts, from evidence for the three
leaves. -/
public theorem gap (policy : Policy.{u}) : proof.Valid policy :=
  Steps.Proof.valid_of_scopedEvidence evidence policy

/-! ## A discriminating proof: `HAVE x + 1 <= y /\ ~flag` -/

@[expose] public def exactResolved : Profile.ResolvedProof :=
  by_elab (quoteResolved Integer.Leaf.Examples.source (withExact []))

@[expose] public def exact : Steps.Proof :=
  (Profile.toProof exactResolved).toOption.get (by decide +kernel)

@[expose] public def exactFact : Term :=
  match exact.tree with
  | .step _ _ _ (.namedHave _ _ fact _ _) _ => fact
  | _ => .boolean false

example : exact.scoped.length = 3 := by decide +kernel

@[expose] public def exactJustification : Scoped := exact.scoped[0]'(by decide +kernel)
@[expose] public def exactContinuation : Scoped := exact.scoped[1]'(by decide +kernel)
@[expose] public def exactQed : Scoped := exact.scoped[2]'(by decide +kernel)

public theorem exact_scoped_eq : exact.scoped = [exactJustification, exactContinuation, exactQed] :=
  by rfl

/-- The implicit proof proves `x < y => flag` from the sequent `F => flag` and the domains. -/
public theorem exact_justification_statement :
    exactJustification.statement = Steps.sequencing stepStatement 2 "h" exactFact ∧
    exactJustification.usable.map (·.origin) = [.domain, .domain, .domain, .step 2 "h"] := by
  refine ⟨rfl, ?_⟩
  decide +kernel

public theorem exact_continuation_statement :
    exactContinuation.statement = Steps.naming stepStatement 2 "h" exactFact := by rfl

/-- `<1> QED` is the same leaf as in `proof`. -/
public theorem exact_qed_obligation : exactQed.obligation = qedLeaf.obligation := by rfl

@[expose] public def exactJustificationAdmitted : Admitted :=
  exactJustification.admit.toOption.get (by decide +kernel)
@[expose] public def exactContinuationAdmitted : Admitted :=
  exactContinuation.admit.toOption.get (by decide +kernel)
@[expose] public def exactQedAdmitted : Admitted := exactQed.admit.toOption.get (by decide +kernel)

public theorem exact_justification_admit :
    exactJustification.admit = .ok exactJustificationAdmitted := Integer.Steps.Examples.ok_get _
public theorem exact_continuation_admit :
    exactContinuation.admit = .ok exactContinuationAdmitted := Integer.Steps.Examples.ok_get _
public theorem exact_qed_admit : exactQed.admit = .ok exactQedAdmitted :=
  Integer.Steps.Examples.ok_get _

/-- Variables `1`–`3` are `x + 1 ≤ y`, `flag` and `x < y`; `4` names `F`, `5` the sequent and
`6` the goal `H => G`, whose negation is the last clause. -/
public theorem exact_justification_cnf : exactJustificationAdmitted.encoding.cnf =
    [[-4, 1], [-4, -2], [4, -1, 2], [-5, -4, 2], [5, 4], [5, -2], [5], [-6, -3, 2], [6, 3],
      [6, -2], [-6]] := by
  decide +kernel

/-- Variables `1`–`4` are `d ≤ 1`, `y < x + d`, `flag` and `x + 1 ≤ y`; `5` names `Gap!Upper`
and `6` names `F`; the last clause is the negated goal. -/
public theorem exact_continuation_cnf : exactContinuationAdmitted.encoding.cnf =
    [[1], [-5, 2, 3], [5, -2], [5, -3], [5], [-6, 4], [-6, -3], [6, -4, 3], [6], [-3]] := by
  decide +kernel

/-- `¬(x < y) ∨ x + 1 ≤ y`. -/
@[expose] public def exactSuccessor : Clause exactJustificationAdmitted.encoding.atoms :=
  [⟨⟨2, by decide +kernel⟩, false⟩, ⟨⟨0, by decide +kernel⟩, true⟩]

/-- `¬(x + 1 ≤ y) ∨ ¬(y < x + d) ∨ ¬(d ≤ 1)`. -/
@[expose] public def exactIntegral : Clause exactContinuationAdmitted.encoding.atoms :=
  [⟨⟨3, by decide +kernel⟩, false⟩, ⟨⟨1, by decide +kernel⟩, false⟩,
    ⟨⟨0, by decide +kernel⟩, false⟩]

public theorem exact_successor_checks :
    Arith.checkClause leafKey _ exactSuccessor Integer.Steps.Examples.successorWeights = true := by
  decide +kernel

public theorem exact_integral_checks :
    Arith.checkClause leafKey _ exactIntegral Integer.Steps.Examples.integralWeights = true := by
  decide +kernel

@[expose] public def exactJustificationCertificate : Scoped.Certificate exactJustification :=
  .ofAdmit exact_justification_admit [exactSuccessor]
@[expose] public def exactContinuationCertificate : Scoped.Certificate exactContinuation :=
  .ofAdmit exact_continuation_admit [exactIntegral]
@[expose] public def exactQedCertificate : Scoped.Certificate exactQed :=
  .ofAdmit exact_qed_admit []

/-- `¬(H => G)` (11) gives `H` (9) and `¬flag` (10); the sequent (7, 4) gives `¬F`, so (3)
`¬(x + 1 ≤ y)`, and the lemma (12) is falsified. The sequent is needed: `H` alone does not give
`flag`. -/
@[expose] public def exactJustificationRefutation : List Silmaril.Logic.SAT.LRAT.Step :=
  [.add 13 [] [11, 9, 10, 7, 4, 3, 12]]

/-- `¬flag` (10) and `F` (9, 6) give `x + 1 ≤ y`; `Gap!Upper` (5, 2) gives `y < x + d`; with
`d ≤ 1` (1) the lemma (11) is falsified. -/
@[expose] public def exactContinuationRefutation : List Silmaril.Logic.SAT.LRAT.Step :=
  [.add 12 [] [10, 9, 6, 5, 2, 1, 11]]

public theorem exact_justification_refutation_checks :
    LRAT.check exactJustificationCertificate.input.cnf exactJustificationRefutation = true := by
  decide +kernel

public theorem exact_continuation_refutation_checks :
    LRAT.check exactContinuationCertificate.input.cnf exactContinuationRefutation = true := by
  decide +kernel

public theorem exact_qed_refutation_checks :
    LRAT.check exactQedCertificate.input.cnf qedRefutation = true := by
  decide +kernel

/-- Without the sequent's clauses the same steps do not refute: the hint list must use it. -/
example : LRAT.check exactJustificationCertificate.input.cnf [.add 13 [] [11, 9, 10, 12]] =
    false := by
  decide +kernel

/-- Evidence for each leaf of the discriminating proof. -/
@[expose] public noncomputable def exactEvidence :
    ∀ leaf ∈ exact.scoped, Steps.ScopedEvidence leaf := by
  intro leaf member
  rw [exact_scoped_eq] at member
  by_cases first : leaf = exactJustification
  · subst first
    exact ⟨exactJustificationCertificate,
      fun _ hC => ⟨Integer.Steps.Examples.successorWeights,
        (List.mem_singleton.mp hC) ▸ exact_successor_checks⟩,
      exactJustificationRefutation, exact_justification_refutation_checks⟩
  by_cases second : leaf = exactContinuation
  · subst second
    exact ⟨exactContinuationCertificate,
      fun _ hC => ⟨Integer.Steps.Examples.integralWeights,
        (List.mem_singleton.mp hC) ▸ exact_integral_checks⟩,
      exactContinuationRefutation, exact_continuation_refutation_checks⟩
  have : leaf = exactQed := by
    rcases List.mem_cons.mp member with rfl | member
    · exact absurd rfl first
    rcases List.mem_cons.mp member with rfl | member
    · exact absurd rfl second
    exact List.mem_singleton.mp member
  subst this
  exact ⟨exactQedCertificate, (fun _ hC => nomatch hC), qedRefutation,
    exact_qed_refutation_checks⟩

/-- The parsed theorem with the discriminating `HAVE`, from evidence for its three leaves. -/
public theorem exact_gap (policy : Policy.{u}) : exact.Valid policy :=
  Steps.Proof.valid_of_scopedEvidence exactEvidence policy

/-- The unnamed form of the same proof, read with the unnamed step's stronger cut: its
implicit proof must prove `F` from `H` and the domains alone. -/
@[expose] public def stronger : Steps.Proof :=
  (Profile.toProofWith .had (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withExact [("<2>h. HAVE", "<2> HAVE"),
      ("<2> QED BY ONLY <2>h, Gap!Upper", "<2> QED BY Gap!Upper")])))).toOption.get
    (by decide +kernel)

/-- Its implicit proof's obligation is `x + 1 <= y /\ ~flag` from `x < y` and the domains,
which `x = 0, y = 1, flag = TRUE` refutes; the exact certificate is not bound to it. -/
public theorem stronger_justification :
    (stronger.scoped[0]?).map (fun leaf => leaf.usable.map (·.origin)) =
      some [.domain, .domain, .domain, .antecedent] ∧
    (stronger.scoped[0]?).map (·.statement.goal) = some exactFact :=
  ⟨by decide +kernel, rfl⟩

public theorem stronger_unbound :
    (stronger.scoped[0]?).map (·.obligation) ≠
      some (.ok exactJustificationCertificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

/-! ## Controls: labels -/

/-- Renaming the step and its citation gives the same obligations, so the same evidence. -/
example : (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [("<2>h. HAVE", "<2>k. HAVE"), ("BY ONLY <2>h,", "BY ONLY <2>k,")])))).toOption.map
      (·.scoped.map (·.obligation)) = some (proof.scoped.map (·.obligation)) := by
  rfl

/-- The old label after a rename names no step. -/
example : (by_elab (Integer.Steps.Examples.refusedEdits Integer.Leaf.Examples.source
    (withNamed [("<2>h. HAVE", "<2>k. HAVE")])) : String) = "stepNotInScope <2>h" := rfl

/-- The name is not in scope before the step. -/
example : (by_elab (Integer.Steps.Examples.refusedEdits Integer.Leaf.Examples.source
    (withNamed [("  <2>h. HAVE", "  <2> USE <2>h\n  <2>h. HAVE")])) : String) =
    "stepNotInScope <2>h" := rfl

/-- A label reused later in the block is refused. -/
example : (by_elab (Integer.Steps.Examples.refusedEdits Integer.Leaf.Examples.source
    (withNamed [("  <2> QED",
      "  <2>h. flag\n    BY ONLY <2>h, Gap!Upper, Width, Small\n  <2> QED")])) : String) =
    "duplicateStepLabel <2>h" := rfl

/-! ## Controls: wrong citations, `ONLY`, `H` and plain `BY` -/

/-- `<2> QED BY ONLY Gap!Upper, Width, Small`: `F` is dropped, and the certificate is not bound
to the leaf, which is invalid (`x = y = 0, d = 1, flag = FALSE`). -/
@[expose] public def only : Steps.Proof :=
  (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [("BY ONLY <2>h, ", "BY ONLY ")])))).toOption.get (by decide +kernel)

example : (only.scoped[1]?).map (fun leaf => leaf.usable.map (·.origin)) =
    some [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain, .domain,
      .hypothesis (some "Upper")] := by decide +kernel

public theorem only_unbound :
    (only.scoped[1]?).map (·.obligation) ≠
      some (.ok continuationCertificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

/-- Citing `Gap!Lower` in place of `<2>h` changes the obligation; the certificate is not
bound. -/
@[expose] public def wrong : Steps.Proof :=
  (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [("BY ONLY <2>h, ", "BY ONLY Gap!Lower, ")])))).toOption.get (by decide +kernel)

public theorem wrong_unbound :
    (wrong.scoped[1]?).map (·.obligation) ≠
      some (.ok continuationCertificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

/-- A plain `<2> QED` without `<2>h` is read by none of the earlier policies: the step adds no
fact that plain `BY` uses, so neither `F` nor `H` can reach it that way. (`LeafPolicy.namedHad`
reads it without `F`: `NamedHave.Plain.Examples.absent`.) -/
example : [LeafPolicy.byOnly, .sufficient, .sequent, .had].all (fun policy =>
    refusalWith policy (by_elab (quoteResolved Integer.Leaf.Examples.source
      (withNamed [("BY ONLY <2>h, ", "BY ")]))) ==
    some (.status (.byFacts false [.hypothesis "Upper", .assumption 1, .assumption 2]))) := by
  decide +kernel

/-- A plain `<2> QED` that cites `<2>h` is not read either under `LeafPolicy.had`
(`LeafPolicy.namedHad` reads it: `NamedHave.Plain.Examples.cited`). -/
example : refusalWith .had (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [("<2> QED BY ONLY", "<2> QED BY")]))) =
    some (.status (.byFacts false [.step ⟨2, "h"⟩, .hypothesis "Upper", .assumption 1,
      .assumption 2])) := by
  decide +kernel

/-! ## Controls: `USE` and `HIDE` -/

/-- `USE <2>h` before a `BY ONLY` leaf that does not cite it: `ONLY` drops it, so the leaf is
`only`'s. -/
example : (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [("  <2> QED BY ONLY <2>h, ", "  <2> USE <2>h\n  <2> QED BY ONLY ")])))).toOption.map
      (·.scoped.map (·.obligation)) = some (only.scoped.map (·.obligation)) := by
  rfl

/-- `USE <2>h` then `HIDE <2>h` gives back the same proof. -/
example : (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [("  <2> QED", "  <2> USE <2>h\n  <2> HIDE <2>h\n  <2> QED")])))).toOption.map
      (·.scoped.map (·.obligation)) = some (proof.scoped.map (·.obligation)) := by
  rfl

/-- Plain `BY` after `USE <2>h` would use `F` in the reference; `LeafPolicy.had` reads no plain
leaf here, so it is refused, not weakened (`LeafPolicy.namedHad` reads it with `F`:
`NamedHave.Plain.Examples.used`). -/
example : refusalWith .had (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [("  <2> QED BY ONLY <2>h, ", "  <2> USE <2>h\n  <2> QED BY ")]))) =
    some (.status (.byFacts false [.hypothesis "Upper", .assumption 1, .assumption 2])) := by
  decide +kernel

/-! ## Controls: nested leakage -/

/-- `<1> QED` cannot cite `<2>h`. -/
example : (by_elab (Integer.Steps.Examples.refusedEdits Integer.Leaf.Examples.source
    (withNamed [("<1> QED BY ONLY <1>1,", "<1> QED BY ONLY <1>1, <2>h,")])) : String) =
    "stepNotInScope <2>h" := rfl

/-- A later step, and a proof nested in it, cite `<2>h` for `F`; the `QED` that cites only that
step does not see `F`. -/
@[expose] public def inner : Steps.Proof :=
  (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [("  <2> QED BY ONLY <2>h, Gap!Upper, Width, Small\n",
      "  <2>1. flag\n    <3>1. flag\n      BY ONLY <2>h, Gap!Upper, Width, Small\n" ++
        "    <3> QED BY ONLY <3>1\n  <2> QED BY ONLY <2>1\n")]))))
    |>.toOption.get (by decide +kernel)

example : (inner.scoped.drop 1).map (fun leaf => (leaf.only, leaf.usable.map (·.origin))) =
    [(true, [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain,
        .domain, .hypothesis (some "Upper"), .step 2 "h"]),
      (true, [.domain, .domain, .domain, .step 3 "1"]),
      (true, [.domain, .domain, .domain, .step 2 "1"]),
      (true, [.domain, .domain, .domain, .hypothesis (some "Lower"), .step 1 "1"])] := by
  decide +kernel

/-- The nested leaf has the continuation's obligation. -/
example : (inner.scoped[1]?).map (·.obligation) = some continuationLeaf.obligation := by rfl

/-- `F` is in the scope of the `QED` that cites `<2>1`, but only a citation of `<2>h` would make
it usable. -/
example : (inner.scoped[3]?).map (fun leaf => (leaf.statement.facts.any (·.origin == .step 2 "h"),
    leaf.usable.any (·.origin == .step 2 "h"))) = some (true, false) := by
  decide +kernel

/-! ## Controls: changed goals and formulas -/

/-- A named `HAVE` on a goal not written `H => G`, here the theorem's goal `flag`, is refused. -/
example : (by_elab (Integer.Steps.Examples.refusedEdits Integer.Leaf.Examples.source
    (withProof "<1>h. HAVE x + 1 <= y\n<1> QED BY ONLY <1>h, Gap!Upper, Width, Small" [])) :
      String) = "unsupportedHave 4" := rfl

/-- `<1>1. x <= y => flag`: the current goal changes, so the implicit proof's obligation does;
the certificate is not bound (the leaf is invalid: `x = y = 0`, `flag = FALSE`). -/
@[expose] public def changedGoal : Steps.Proof :=
  (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [("<1>1. x < y => flag", "<1>1. x <= y => flag")])))).toOption.get
    (by decide +kernel)

public theorem changed_goal_unbound :
    (changedGoal.scoped[0]?).map (·.obligation) ≠
      some (.ok justificationCertificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

/-- `HAVE x + 2 <= y`: both parts change; neither certificate is bound. The implicit proof is
invalid (`x = 0, y = 1, flag = FALSE`). -/
@[expose] public def changed : Steps.Proof :=
  (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [("HAVE x + 1 <= y", "HAVE x + 2 <= y")])))).toOption.get (by decide +kernel)

public theorem changed_justification_unbound :
    (changed.scoped[0]?).map (·.obligation) ≠
      some (.ok justificationCertificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

public theorem changed_continuation_unbound :
    (changed.scoped[1]?).map (·.obligation) ≠
      some (.ok continuationCertificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

/-- An `F` outside the typed fragment is not decided, so its sequent would not be the reading
of `ASSUME F PROVE G`: refused. -/
example : refusal (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [("HAVE x + 1 <= y", "HAVE x * y < 3")]))) = some .premise := by
  decide +kernel

/-- An `H` outside the typed fragment does not block the step, which proves `H => G` itself, but
the implicit proof's obligation then has no typed encoding. The unnamed step refuses it
(`Have.Examples`). -/
example : ((Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [("<1>1. x < y => flag", "<1>1. x * y < 3 => flag")])))).toOption.bind
      (·.scoped[0]?)).map (fun leaf => leaf.admit.toOption.isSome) = some false := by
  decide +kernel

/-! ## Controls: rejected and missing evidence -/

/-- The unnamed proof's implicit-proof certificate is not bound to this implicit proof. -/
public theorem unnamed_certificate_unbound :
    some justificationLeaf.obligation ≠
      some (.ok Have.Examples.justificationCertificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

/-- A refutation that skips the integer lemma is rejected. -/
example : LRAT.check justificationCertificate.input.cnf [.add 10 [] [8, 6, 7, 4, 1]] = false := by
  decide +kernel

example : refusal (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [("<2> QED BY ONLY <2>h, Gap!Upper, Width, Small", "<2> QED OMITTED")]))) =
    some (.status .omitted) := by
  decide +kernel
example : refusal (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [("<2> QED BY ONLY <2>h, Gap!Upper, Width, Small", "<2> QED")]))) =
    some (.status .missing) := by
  decide +kernel
example : refusal (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [("<2> QED BY ONLY <2>h, Gap!Upper, Width, Small", "<2> QED OBVIOUS")]))) =
    some (.status .obvious) := by
  decide +kernel

/-- The implicit proof is a leaf of the proof: the cut requires its evidence too. -/
example : justificationLeaf ∈ proof.scoped := by rw [scoped_eq]; exact List.mem_cons_self

end Silmaril.ProofFormats.TLA.Integer.NamedHave.Examples
