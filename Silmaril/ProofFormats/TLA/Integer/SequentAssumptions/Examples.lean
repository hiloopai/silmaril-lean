module

public import Silmaril.ProofFormats.TLA.Integer.NamedHave.Plain.Evidence
public import Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples
public meta import Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples
import Silmaril.Logic.LinArith.Integer.Thms
import Silmaril.Logic.SAT.LRAT.Thms
import Silmaril.Logic.Temporal.TLA.LeafScope.Thms
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
public meta import Lean

/-! # A named `<n>l. SUFFICES ASSUME H₁, H₂ PROVE F` that needs both assumptions

The theorem `Gap` of `Integer.Leaf.Examples`, whose goal is `flag`, with this proof in place of
its leaf:

```
<1>s. SUFFICES ASSUME x < y, y < x + d PROVE flag
  BY ONLY <1>s, Gap!Lower, Gap!Upper, Width
<1> QED BY ONLY <1>s, Width, Small
```

The two assumptions are independent: each holds where the other fails (`x = 0, y = 1, d = 1`
and `x = y = 0, d = 1`), and both are needed on each side of the step.

**Reference audit** (pinned tlapm `290e5f0`, accepted archive `9483aa49…`, `-N --printallobs`,
and the backends, whose printed obligations expand `<1>s`; TLA+2 §§7.4.4, 7.6.2; tlapm
`Proof.Gen.prove_assertion`, `assumed_facts`; `tests/semantics/tla-sequent-assumptions/check.py`
repeats it on 32 sources). The label was read on each side of the step, with two assumptions,
and not carried over from the one-assumption step of `NamedSequentSuffices.Examples`:

* **Justification** (the step's proof; goal `flag`). The sequent
  `ASSUME x < y, y < x + d PROVE flag` is visible uncited, as for the unnamed step, and `ONLY`
  drops it. `<1>s` denotes the sequent: `BY ONLY <1>s` proves `x < y => (y < x + d => flag)`,
  and proves neither `x < y` nor `y < x + d`, which are not facts. The SMT back end prints the
  sequent, curried, as `(=> H₁ (=> H₂ F))`. Without `Gap!Lower`, or without `Gap!Upper`, the
  leaf is not proved: the sequent needs both assumptions discharged.
* **Continuation** (the rest of the block; goal `flag`). `<1>s` denotes **one combined fact**,
  the conjunction `/\ x < y /\ y < x + d`, not two component facts, and `BY ONLY <1>s` proves
  each assumption. Neither assumption is visible uncited: plain `QED BY Width, Small` sees
  neither, and is not proved. `USE <1>s` makes the conjunction usable at a plain leaf, and
  `ONLY` ignores the `USE`. A block nested in the continuation sees it only when it cites
  `<1>s`. With either assumption dropped from the step, the cited `QED` is not proved.
* **After the block.** `<2>s` is not found (`Operator "<2>s" not found`).
* **Unnamed step** (read in `SequentComponents.Examples`). Each assumption is its own visible
  fact in the continuation (component facts), and `ONLY` drops both; the sequent is visible in
  the justification under a generated name.

**What the client admits.** Only `ProofFrontEnd.prepareProofWith` projects the named step, with
any number of ordinary formula assumptions (`ProofFrontEnd.ProfiledProof.namedSufficesSequent`,
with the `Hᵢ` and `F` lowered separately). The adapter gives `Steps.Tree.namedSufficesSequent`,
whose cut is the list cut `Steps.Statement.valid_of_sequentCut` with the combined continuation
(`Steps.Statement.valid_of_combinedCut`):

* in the justification, the conditional `x < y => (y < x + d => flag)` (`Steps.conditionals`,
  built by the kernel where both assumptions are decided) is one `Origin.namedSufficient 1 "s"`
  fact, which plain `BY` uses, `ONLY` drops and `<1>s` cites;
* in the continuation, the conjunction `x < y /\ y < x + d` (`Steps.conjunction`) is one
  `Origin.step 1 "s"` fact, which only `<1>s` cites. No assumption is a fact on its own.

The unnamed step with several assumptions is the components instance of the same list cut
(`Steps.Statement.valid_of_componentsCut`), with a front-end key per assumption
(`FactRef.component`); `SequentComponents.Examples` reads it and contrasts it with this one.

Fixtures:

* **Cited** (`proof`, `gap`). The proof above, under the default `Profile.toProof`, certified
  leaf by leaf from exactly its usable facts. `justification_scope` and `continuation_scope` show
  that each leaf's statement is the kernel's (`Steps.namedAssumingSequent`,
  `Steps.namedOpening`); `cited_usable` and `cited_meanings` check citations, origins and the two
  meanings of `<1>s`, and `scopes` that each side has exactly one new fact.
* **Plain justification** (`plain_gap`). `BY Gap!Lower, Gap!Upper, Width` under
  `LeafPolicy.namedSufficient`; the same obligations.
* **Nested.** Steps nested on each side citing `<1>s` have that side's obligation.
* **Discriminating, refuted in Lean by a valuation** (`d`, `x`, `y`; `flag = FALSE`):
  * a missing assumption: the step without `y < x + d` (`missingSecond_invalid`, `0, 0, 1`) or
    without `x < y` (`missingFirst_invalid`, `1, 0, 0`) does not prove the cited `QED`; and the
    justification without `Gap!Upper` (`justificationLower_invalid`, `0, 0, 1`) or without
    `Gap!Lower` (`justificationUpper_invalid`, `0, 1, 0`), which a conditional missing either
    assumption would prove;
  * an assumption leaking into the justification: a step nested in it cannot prove `x < y`
    (`leakFirst_invalid`, `0, 1, 0`) or `y < x + d` (`leakSecond_invalid`, `0, 0, 1`) from
    `<1>s`;
  * `ONLY` dropping uncited facts: `BY ONLY Gap!Lower, Gap!Upper, Width` in the justification
    (`onlyJustification_invalid`, `2, 0, 1`), `QED BY ONLY Width, Small`
    (`onlyQed_invalid`, `1, 0, 0`), and the same after `USE <1>s` (`usedOnly_invalid`).
* **Refused, not weakened.** A plain `QED`, with or without `USE <1>s` (`Error.status`);
  `HIDE <1>s` in the justification (`Error.selection`); `<2>s` after its block
  (`stepNotInScope`); an undecided assumption (`Error.premise`); a `NEW` beside an ordinary
  assumption (`unsupportedSuffices`); a labelled assumption
  (`unsupportedLabel`).
-/

namespace Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples

open Silmaril.Logic.Temporal.TLA
open Smt.Integer Smt.Integer.Leaf DataElab DataElab.Tagged Resolution
open ProofFrontEnd (FactRef ProfiledProof)
open LeafScope (Origin Citation LeafPolicy)
open Silmaril.Logic.Smt.DPLLT (Arith.checkClause Clause)
open Silmaril.Logic.SAT (LRAT.check)
open Integer.Steps.Examples (quoteResolved refusedEdits)
open Integer.NamedHave.Plain.Examples (evidenceOf)
open Integer.SequentSuffices.Examples renaming refusalWith → refusal

universe u

meta section

/-- The proof of `Gap` with the named step, its justification and its `QED`. -/
public def assumptionsProof : String :=
  "<1>s. SUFFICES ASSUME x < y, y < x + d PROVE flag\n" ++
    "  BY ONLY <1>s, Gap!Lower, Gap!Upper, Width\n<1> QED BY ONLY <1>s, Width, Small"
public def citedLine : String := "  BY ONLY <1>s, Gap!Lower, Gap!Upper, Width\n"
public def citedQed : String := "<1> QED BY ONLY <1>s, Width, Small"

/-- `Gap` with `assumptionsProof`, then `edits`. -/
public def withAssumptions (edits : List (String × String)) : List (String × String) :=
  Integer.Suffices.Examples.withProof assumptionsProof edits

end

set_option maxRecDepth 8192

/-! ## The proof as the shared front end resolves it -/

@[expose] public def resolved : Profile.ResolvedProof :=
  by_elab (quoteResolved Integer.Leaf.Examples.source (withAssumptions []))

/-- Both assumptions reach the client, lowered separately. In the justification `<1>s` resolves
to the sequent (`FactRef.sufficient`); in `QED` it resolves to the step (`FactRef.step`), and
the sequent is not in scope. -/
example : (match resolved.proof with
    | .namedSufficesSequent name unit premises _ (.leaf justStatus justUsable)
        (.leaf qedStatus qedUsable) =>
      some (decide (name = ⟨1, "s"⟩) && premises.length == 2 &&
        justStatus == .byFacts true
          [.sufficient unit, .hypothesis "Lower", .hypothesis "Upper", .assumption 1] [] &&
        justUsable.contains (.sufficient unit) && !justUsable.contains (.step ⟨1, "s"⟩) &&
        qedStatus == .byFacts true [.step ⟨1, "s"⟩, .assumption 1, .assumption 2] [] &&
        qedUsable.contains (.step ⟨1, "s"⟩) && !qedUsable.contains (.sufficient unit))
    | _ => none) = some true := by
  decide +kernel

/-- The typed proof, under the default policy. -/
@[expose] public def proof : Steps.Proof :=
  (Profile.toProof resolved).toOption.get (by decide +kernel)

public theorem same_statement : proof.statement = Integer.Leaf.Examples.leaf.statement := by rfl

/-- The step's two assumptions and conclusion, lowered separately by the front end. -/
@[expose] public def first : Term :=
  match proof.tree with
  | .namedSufficesSequent _ _ [first, _] _ _ _ => first
  | _ => .boolean false

@[expose] public def second : Term :=
  match proof.tree with
  | .namedSufficesSequent _ _ [_, second] _ _ _ => second
  | _ => .boolean false

@[expose] public def conclusion : Term :=
  match proof.tree with
  | .namedSufficesSequent _ _ _ conclusion _ _ => conclusion
  | _ => .boolean false

/-- The tree is the named cut over both assumptions. -/
public theorem tree_shape : (match proof.tree with
    | .namedSufficesSequent level label premises conclusion (.leaf _) (.leaf _) =>
      some (level, label, premises, conclusion)
    | _ => none) = some (1, "s", [first, second], conclusion) := by
  rfl

/-- `x < y` and `flag` are the assumption and conclusion of the one-assumption step. -/
example : first = SequentSuffices.Examples.premise ∧
    conclusion = SequentSuffices.Examples.conclusion := ⟨rfl, rfl⟩

/-- Both assumptions are decided over the context before the step, so the conditional is a
fact of the justification. -/
public theorem decided : [first, second].all (Steps.decides proof.statement) = true := by
  decide +kernel

example : proof.scoped.length = 2 := by decide +kernel

@[expose] public def justificationLeaf : Scoped := proof.scoped[0]'(by decide +kernel)
@[expose] public def continuationLeaf : Scoped := proof.scoped[1]'(by decide +kernel)

public theorem scoped_eq : proof.scoped = [justificationLeaf, continuationLeaf] := by rfl

/-- The justification's statement is the kernel's: the context and the conditional. -/
public theorem justification_scope : justificationLeaf.statement =
    Steps.namedAssumingSequent proof.statement 1 "s" [first, second] conclusion := by
  rfl

/-- The continuation's statement is the kernel's: the context and the conjunction, proving
`F`. -/
public theorem continuation_scope : continuationLeaf.statement =
    Steps.namedOpening proof.statement 1 "s" [first, second] conclusion := by
  rfl

/-- Each leaf cites `<1>s` with the meaning tlapm gives it there. -/
public theorem cited_usable :
    justificationLeaf.citations = [.namedSufficient 1 "s", .hypothesis "Gap" "Lower",
      .hypothesis "Gap" "Upper", .assumption "Width"] ∧
    justificationLeaf.usable.map (·.origin) =
      [.assumption (some "Width"), .domain, .domain, .domain, .hypothesis (some "Lower"),
        .hypothesis (some "Upper"), .namedSufficient 1 "s"] ∧
    continuationLeaf.citations = [.step 1 "s", .assumption "Width", .assumption "Small"] ∧
    continuationLeaf.usable.map (·.origin) =
      [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain, .domain,
        .step 1 "s"] := by
  decide +kernel

/-- The justification's `<1>s` is the curried conditional `H₁ => (H₂ => F)`, as tlapm's SMT back
end prints the sequent; `QED`'s is the one conjunction `H₁ /\ H₂`, and proves `F`. -/
public theorem cited_meanings :
    justificationLeaf.usable.getLast?.map (·.term) =
      some (Steps.conditional first (Steps.conditional second conclusion)) ∧
    continuationLeaf.usable.getLast?.map (·.term) = some (.logic .and first second) ∧
    continuationLeaf.statement.goal = conclusion := ⟨rfl, rfl, rfl⟩

/-- Each side has exactly one fact of the step, behind its own origin: the conditional in the
justification and the conjunction in the continuation. Neither assumption is a fact on its
own on either side, and neither side has the other's fact. -/
public theorem scopes :
    justificationLeaf.statement.facts.length = proof.statement.facts.length + 1 ∧
    justificationLeaf.statement.facts.all (·.origin != .step 1 "s") = true ∧
    continuationLeaf.statement.facts.length = proof.statement.facts.length + 1 ∧
    continuationLeaf.statement.facts.all (·.origin != .namedSufficient 1 "s") = true := by
  decide +kernel

/-! ## Certificates, bound to each leaf's obligation -/

@[expose] public def justificationAdmitted : Admitted :=
  justificationLeaf.admit.toOption.get (by decide +kernel)
@[expose] public def continuationAdmitted : Admitted :=
  continuationLeaf.admit.toOption.get (by decide +kernel)

public theorem justification_admit : justificationLeaf.admit = .ok justificationAdmitted :=
  Integer.Steps.Examples.ok_get _
public theorem continuation_admit : continuationLeaf.admit = .ok continuationAdmitted :=
  Integer.Steps.Examples.ok_get _

/-- Variables `1`, `2` and `3` are `x < y`, `flag` and `y < x + d`; `4` and `5` name `Gap!Lower`
and `Gap!Upper`; `6` names `y < x + d => flag` and `7` the conditional; the last clause is the
negated goal. -/
public theorem justification_cnf : justificationAdmitted.encoding.cnf =
    [[-4, 1, 2], [4, -1], [4, -2], [4], [-5, 3, 2], [5, -3], [5, -2], [5], [-6, -3, 2], [6, 3],
      [6, -2], [-7, -1, 6], [7, 1], [7, -6], [7], [-2]] := by
  decide +kernel

/-- Variable `1` is `d ≤ 1`, `2` and `3` the two assumptions, `4` `flag`; `5` names the
conjunction, the one fact of the step; the last clause is the negated goal. -/
public theorem continuation_cnf : continuationAdmitted.encoding.cnf =
    [[1], [-5, 2], [-5, 3], [5, -2, -3], [5], [-4]] := by
  decide +kernel

@[expose] public def justificationCertificate : Scoped.Certificate justificationLeaf :=
  .ofAdmit justification_admit []

/-- `¬(d ≤ 1) ∨ ¬H₁ ∨ ¬H₂`: `x < y`, `y < x + d` and `d ≤ 1` are inconsistent over the
integers. -/
@[expose] public def integral : Clause continuationAdmitted.encoding.atoms :=
  [⟨⟨0, by decide +kernel⟩, false⟩, ⟨⟨1, by decide +kernel⟩, false⟩,
    ⟨⟨2, by decide +kernel⟩, false⟩]

@[expose] public def continuationCertificate : Scoped.Certificate continuationLeaf :=
  .ofAdmit continuation_admit [integral]

public theorem integral_checks :
    Arith.checkClause leafKey _ integral Integer.Steps.Examples.integralWeights = true := by
  decide +kernel

/-- `¬flag` (16), `Gap!Lower` (4, 1) and `Gap!Upper` (8, 5) give `x < y` and `y < x + d`; the
conditional (15, 12) then gives `y < x + d => flag`, which (9) falsifies. No integer lemma is
needed. -/
@[expose] public def justificationRefutation : List Silmaril.Logic.SAT.LRAT.Step :=
  [.add 17 [] [16, 4, 1, 8, 5, 15, 12, 9]]

/-- `d ≤ 1` (1) is a unit; the conjunction (5) gives both assumptions (2, 3); the lemma (7) is
then falsified. -/
@[expose] public def continuationRefutation : List Silmaril.Logic.SAT.LRAT.Step :=
  [.add 8 [] [1, 5, 2, 3, 7]]

public theorem justification_refutation_checks :
    LRAT.check justificationCertificate.input.cnf justificationRefutation = true := by
  decide +kernel

public theorem continuation_refutation_checks :
    LRAT.check continuationCertificate.input.cnf continuationRefutation = true := by
  decide +kernel

/-- The justification: the domains, `Width`, both hypotheses and the conditional entail
`flag`. -/
public theorem justification_valid (policy : Policy.{u}) : justificationLeaf.Valid policy :=
  justificationCertificate.valid_of_lrat (fun _ hC => nomatch hC)
    justificationRefutation justification_refutation_checks policy

/-- `QED`: `Width`, `Small`, the domains and the conjunction entail `F`. -/
public theorem continuation_valid (policy : Policy.{u}) : continuationLeaf.Valid policy :=
  continuationCertificate.valid_of_lrat
    (fun _ hC => ⟨Integer.Steps.Examples.integralWeights,
      (List.mem_singleton.mp hC) ▸ integral_checks⟩)
    continuationRefutation continuation_refutation_checks policy

/-- Evidence for each leaf, bound to its own obligation. -/
@[expose] public noncomputable def evidence :
    ∀ leaf ∈ proof.scoped, Steps.ScopedEvidence leaf := by
  intro leaf member
  rw [scoped_eq] at member
  by_cases h : leaf = justificationLeaf
  · subst h
    exact ⟨justificationCertificate, (fun _ hC => nomatch hC), justificationRefutation,
      justification_refutation_checks⟩
  · have : leaf = continuationLeaf := by
      rcases List.mem_cons.mp member with rfl | member
      · exact absurd rfl h
      · exact List.mem_singleton.mp member
    subst this
    exact ⟨continuationCertificate,
      fun _ hC => ⟨Integer.Steps.Examples.integralWeights,
        (List.mem_singleton.mp hC) ▸ integral_checks⟩,
      continuationRefutation, continuation_refutation_checks⟩

/-- The parsed theorem, by the named list cut, from evidence for both leaves. -/
public theorem gap (policy : Policy.{u}) : proof.Valid policy :=
  Steps.Proof.valid_of_scopedEvidence evidence policy

/-- The same, from the two leaf judgments and the named cut alone. -/
example (policy : Policy.{u}) : proof.statement.obligation.Valid policy :=
  Steps.Statement.valid_of_namedSufficesSequent (level := 1) (label := "s")
    (premises := [first, second]) (conclusion := conclusion)
    (justification_scope ▸ Scoped.valid_statement (justification_valid policy))
    (continuation_scope ▸ Scoped.valid_statement (continuation_valid policy))

/-! ## Plain justification: `BY Gap!Lower, Gap!Upper, Width` -/

@[expose] public def plain : Steps.Proof :=
  (Profile.toProofWith .namedSufficient (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withAssumptions [(citedLine, "  BY Gap!Lower, Gap!Upper, Width\n")])))).toOption.get
    (by decide +kernel)

/-- The sequent is usable uncited, as in the unnamed form; no citation is added for it. -/
example : (plain.scoped[0]?).map (fun leaf => (leaf.only, leaf.usable.getLast?.map (·.origin))) =
    some (false, some (.namedSufficient 1 "s")) := by
  decide +kernel

public theorem plain_obligations :
    plain.scoped.map (·.obligation) = proof.scoped.map (·.obligation) := by
  rfl

public theorem plain_gap (policy : Policy.{u}) : plain.Valid policy :=
  Steps.Proof.valid_of_scopedEvidence (evidenceOf plain_obligations evidence) policy

/-! ## Nested proofs inherit each side's meaning -/

/-- A step nested in the justification citing `<1>s` has the justification's obligation. -/
example : ((Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withAssumptions [(citedLine, "  <2>1. flag\n    BY ONLY <1>s, Gap!Lower, Gap!Upper, Width\n" ++
      "  <2> QED BY ONLY <2>1\n")])))).toOption.bind (·.scoped[0]?)).map (·.obligation) =
    some justificationLeaf.obligation := by
  rfl

/-- A step nested in the continuation citing `<1>s` has the continuation's obligation. -/
example : ((Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withAssumptions [(citedQed, "<1>1. flag\n  BY ONLY <1>s, Width, Small\n" ++
      "<1> QED BY ONLY <1>1")])))).toOption.bind (·.scoped[1]?)).map (·.obligation) =
    some continuationLeaf.obligation := by
  rfl

/-! ## Discriminating controls, refuted by a valuation

Each control is a leaf of a parsed proof whose obligation fails at an integer valuation of `d`,
`x` and `y` with `flag = FALSE` (`Scoped.not_valid_of_assignment`). -/

/-- The valuation `d`, `x`, `y` of `Gap`'s integer constants, by their declaration sites. -/
@[expose] public def valuation (d x y : Int) : BindingId → Int
  | .declared ⟨_, [.unit 0, .member 0]⟩ => d
  | .declared ⟨_, [.unit 4, .member 0]⟩ => x
  | .declared ⟨_, [.unit 6, .member 0]⟩ => y
  | _ => 0

/-- A leaf of `p` at `index`. -/
@[expose] public def leafAt (p : Except Profile.Error Steps.Proof) (index : Nat) : Option Scoped :=
  p.toOption.bind (·.scoped[index]?)

/-- A leaf that is admitted, and whose admitted obligation fails at `valuation d x y` with
`flag = FALSE`, is invalid in every policy. -/
public theorem invalid_at {leaf : Scoped} (admitted : leaf.admit.toOption.isSome) (d x y : Int)
    (sorted : ∀ q ∈ (leaf.admit.toOption.get admitted).problem.context, q.2 = .bool →
      (q.1, Kind.int) ∉ (leaf.admit.toOption.get admitted).problem.context)
    (sat : ((leaf.admit.toOption.get admitted).problem.assertions.all fun φ =>
      (assignmentModel (leaf.admit.toOption.get admitted).problem.context (valuation d x y)
        fun _ => false).eval φ) = true)
    (policy : Policy.{u}) : ¬ leaf.Valid policy :=
  Scoped.not_valid_of_assignment (Integer.Steps.Examples.ok_get admitted) sorted
    fun φ member => List.all_eq_true.mp sat φ member

/-! ### A missing assumption -/

/-- The step without `y < x + d`, with the same `QED`. -/
@[expose] public def missingSecond : Scoped :=
  (leafAt (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withAssumptions [("ASSUME x < y, y < x + d", "ASSUME x < y")])))) 1).get (by decide +kernel)

/-- With `x < y` alone, `QED` is invalid: `d = 1, x = 0, y = 1`. -/
public theorem missingSecond_invalid (policy : Policy.{u}) : ¬ missingSecond.Valid policy :=
  invalid_at (by decide +kernel) 1 0 1 (by decide +kernel) (by decide +kernel) policy

/-- The step without `x < y`, with the same `QED`. -/
@[expose] public def missingFirst : Scoped :=
  (leafAt (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withAssumptions [("ASSUME x < y, y < x + d", "ASSUME y < x + d")])))) 1).get
    (by decide +kernel)

/-- With `y < x + d` alone, `QED` is invalid: `d = 1, x = y = 0`. -/
public theorem missingFirst_invalid (policy : Policy.{u}) : ¬ missingFirst.Valid policy :=
  invalid_at (by decide +kernel) 1 0 0 (by decide +kernel) (by decide +kernel) policy

/-- The justification without `Gap!Upper`: a conditional that dropped `y < x + d` would prove
it. -/
@[expose] public def justificationLower : Scoped :=
  (leafAt (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withAssumptions [(citedLine, "  BY ONLY <1>s, Gap!Lower, Width\n")])))) 0).get
    (by decide +kernel)

/-- Invalid at `d = 0, x = 0, y = 1`, where `y < x + d` fails. -/
public theorem justificationLower_invalid (policy : Policy.{u}) :
    ¬ justificationLower.Valid policy :=
  invalid_at (by decide +kernel) 0 0 1 (by decide +kernel) (by decide +kernel) policy

/-- The justification without `Gap!Lower`: a conditional that dropped `x < y` would prove it. -/
@[expose] public def justificationUpper : Scoped :=
  (leafAt (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withAssumptions [(citedLine, "  BY ONLY <1>s, Gap!Upper, Width\n")])))) 0).get
    (by decide +kernel)

/-- Invalid at `d = 0, x = 1, y = 0`, where `x < y` fails. -/
public theorem justificationUpper_invalid (policy : Policy.{u}) :
    ¬ justificationUpper.Valid policy :=
  invalid_at (by decide +kernel) 0 1 0 (by decide +kernel) (by decide +kernel) policy

/-! ### An assumption leaking into the justification -/

/-- A step nested in the justification asserting `x < y` from `<1>s`. -/
@[expose] public def leakFirst : Scoped :=
  (leafAt (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withAssumptions [(citedLine, "  <2>1. x < y\n    BY ONLY <1>s, Width\n" ++
      "  <2> QED BY ONLY <1>s, Gap!Lower, Gap!Upper, Width\n")])))) 0).get (by decide +kernel)

/-- `<1>s` is the sequent there, and `x < y` is no fact: invalid at `d = 0, x = 1, y = 0`. -/
public theorem leakFirst_invalid (policy : Policy.{u}) : ¬ leakFirst.Valid policy :=
  invalid_at (by decide +kernel) 0 1 0 (by decide +kernel) (by decide +kernel) policy

/-- A step nested in the justification asserting `y < x + d` from `<1>s`. -/
@[expose] public def leakSecond : Scoped :=
  (leafAt (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withAssumptions [(citedLine, "  <2>1. y < x + d\n    BY ONLY <1>s, Width\n" ++
      "  <2> QED BY ONLY <1>s, Gap!Lower, Gap!Upper, Width\n")])))) 0).get (by decide +kernel)

/-- `y < x + d` is no fact either: invalid at `d = 0, x = 0, y = 1`. -/
public theorem leakSecond_invalid (policy : Policy.{u}) : ¬ leakSecond.Valid policy :=
  invalid_at (by decide +kernel) 0 0 1 (by decide +kernel) (by decide +kernel) policy

/-- Neither leaking step's scope has an assumption or the conjunction as a fact: its only fact
of the step is the conditional. -/
example : [leakFirst, leakSecond].all (fun leaf =>
    leaf.statement.facts.length == proof.statement.facts.length + 1 &&
      leaf.statement.facts.getLast?.map (·.origin) == some (.namedSufficient 1 "s")) := by
  decide +kernel

/-! ### `ONLY` drops uncited facts -/

/-- `BY ONLY Gap!Lower, Gap!Upper, Width` in the justification: the sequent is in scope but
dropped. -/
@[expose] public def onlyJustification : Scoped :=
  (leafAt (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withAssumptions [(citedLine, "  BY ONLY Gap!Lower, Gap!Upper, Width\n")])))) 0).get
    (by decide +kernel)

example : (onlyJustification.statement.facts.any (·.origin == .namedSufficient 1 "s"),
    onlyJustification.usable.any (·.origin == .namedSufficient 1 "s")) = (true, false) := by
  decide +kernel

/-- Invalid at `d = 2, x = 0, y = 1`. -/
public theorem onlyJustification_invalid (policy : Policy.{u}) :
    ¬ onlyJustification.Valid policy :=
  invalid_at (by decide +kernel) 2 0 1 (by decide +kernel) (by decide +kernel) policy

/-- `QED BY ONLY Width, Small`: the conjunction is in scope but not cited. -/
@[expose] public def onlyQed : Scoped :=
  (leafAt (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withAssumptions [(citedQed, "<1> QED BY ONLY Width, Small")])))) 1).get (by decide +kernel)

example : (onlyQed.statement.facts.any (·.origin == .step 1 "s"),
    onlyQed.usable.any (·.origin == .step 1 "s")) = (true, false) := by
  decide +kernel

/-- Invalid at `d = 1, x = y = 0`. -/
public theorem onlyQed_invalid (policy : Policy.{u}) : ¬ onlyQed.Valid policy :=
  invalid_at (by decide +kernel) 1 0 0 (by decide +kernel) (by decide +kernel) policy

/-- `USE <1>s` then `BY ONLY` without it: `ONLY` ignores the `USE`. -/
@[expose] public def usedOnly : Scoped :=
  (leafAt (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withAssumptions [(citedQed, "<1> USE <1>s\n<1> QED BY ONLY Width, Small")])))) 1).get
    (by decide +kernel)

example : usedOnly.obligation = onlyQed.obligation := by rfl

public theorem usedOnly_invalid (policy : Policy.{u}) : ¬ usedOnly.Valid policy :=
  invalid_at (by decide +kernel) 1 0 0 (by decide +kernel) (by decide +kernel) policy

/-! ## Refused, not weakened -/

/-- A plain `QED`, with or without `USE <1>s`: no policy reads plain `BY` in the continuation,
whose only fact of the step must be cited. -/
example : [LeafPolicy.byOnly, .sufficient, .sequent, .had, .namedHad, .namedSufficient].all
    (fun policy => refusal policy (by_elab (quoteResolved Integer.Leaf.Examples.source
      (withAssumptions [(citedQed, "<1> QED BY Width, Small")]))) ==
      some (.status (.byFacts false [.assumption 1, .assumption 2] []))) := by
  decide +kernel
example : refusal .namedSufficient (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withAssumptions [(citedQed, "<1> USE <1>s\n<1> QED BY Width, Small")]))) =
    some (.status (.byFacts false [.assumption 1, .assumption 2] [])) := by
  decide +kernel

/-- `HIDE <1>s` in the justification: the front end drops the sequent and the plain selection
keeps it. -/
example : refusal .namedSufficient (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withAssumptions [(citedLine,
      "  <2> USE <1>s\n  <2> HIDE <1>s\n  <2> QED BY Gap!Lower, Gap!Upper, Width\n")]))) =
    some .selection := by
  decide +kernel

/-- `<2>s` cited after its block. -/
example : (by_elab (refusedEdits Integer.Leaf.Examples.source
    (Integer.Suffices.Examples.withProof
      ("<1>1. flag\n  <2>s. SUFFICES ASSUME x < y, y < x + d PROVE flag\n" ++
        "    BY ONLY <2>s, Gap!Lower, Gap!Upper, Width\n" ++
        "  <2> QED BY ONLY <2>s, Width, Small\n<1> QED BY ONLY <1>1, <2>s") [])) : String) =
    "stepNotInScope <2>s" := rfl

/-- An assumption outside the typed fragment is not decided, whichever its position. -/
example : refusal .byOnly (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withAssumptions [("ASSUME x < y, y < x + d", "ASSUME x < y, x * y < 3")]))) =
    some .premise := by
  decide +kernel

/-- `NEW` or a label beside an ordinary assumption stays refused. (The unnamed step with two
ordinary assumptions is read: `SequentComponents.Examples`.) -/
example : (by_elab (refusedEdits Integer.Leaf.Examples.source
    (withAssumptions [("ASSUME x < y, y < x + d", "ASSUME x < y, NEW z \\in Int")])) : String) =
    "unsupportedSuffices 4" := rfl
example : (by_elab (refusedEdits Integer.Leaf.Examples.source
    (withAssumptions [("ASSUME x < y, y < x + d", "ASSUME x < y, B :: y < x + d")])) :
    String) =
    "Silmaril.Logic.Temporal.TLA.ProofFrontEnd.ProfileDiagnostic.frontEnd\n  (Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Diagnostic.unsupportedLabel 4 \"B\")" := rfl

end Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples
