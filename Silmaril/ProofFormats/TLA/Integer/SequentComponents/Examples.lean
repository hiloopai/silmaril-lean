module

public import Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples
public meta import Silmaril.ProofFormats.TLA.Integer.SequentAssumptions.Examples
import Silmaril.Logic.LinArith.Integer.Thms
import Silmaril.Logic.SAT.LRAT.Thms
import Silmaril.Logic.Temporal.TLA.LeafScope.Thms
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
public meta import Lean

/-! # An unnamed `SUFFICES ASSUME H₁, H₂ PROVE F` whose assumptions are separate facts

The theorem `Gap` of `Integer.Leaf.Examples`, whose goal is `flag`, with this proof in place of
its leaf:

```
<1> SUFFICES ASSUME x < y, y < x + d PROVE flag
  BY Gap!Lower, Gap!Upper, Width
<1> QED BY Width, Small
```

The two assumptions are independent (each holds where the other fails), and both are needed on
each side of the step, as in `SequentAssumptions.Examples`, which reads the named step.

**Reference audit** (pinned tlapm `290e5f0`, accepted archive `9483aa49…`, `-N --printallobs`,
and the backends; TLA+2 §7.4.4; tlapm `Proof.Gen.prove_assertion`;
`tests/semantics/tla-sequent-components/check.py` repeats it on 27 sources):

* **Justification** (goal `flag`). The sequent `ASSUME x < y, y < x + d PROVE flag` is visible
  uncited, under a generated name, and `ONLY` drops it. Neither assumption is a fact there, nor in
  a block nested in it. The justification needs both hypotheses of the theorem.
* **Continuation** (goal `flag`). Each assumption is its own visible fact, in source order
  (**component facts**): neither the sequent nor their conjunction is a fact. No citation names
  them, `ONLY` drops both, and both reach every block nested in the continuation. With either
  assumption dropped from the step, `QED` is not proved.
* **Sibling.** A step after the step that encloses the `SUFFICES` sees neither assumption.
* **Named contrast.** With `<1>s.` the continuation instead has one fact, the conjunction behind
  `<1>s`, which no plain leaf sees (`SequentAssumptions.Examples`).

**What the client admits.** Only `ProofFrontEnd.prepareProofWith` projects the step
(`ProofFrontEnd.ProfiledProof.sufficesComponents`), with each `Hᵢ` and `F` lowered separately and
each `Hᵢ` paired with its own key, its projected unit (`FactRef.component`). The adapter gives
`Steps.Tree.sufficesComponents`, whose cut is the components instance of the list cut
(`Steps.Statement.valid_of_sufficesComponents`, `Steps.Statement.valid_of_componentsCut`):

* in the justification, the conditional `x < y => (y < x + d => flag)` (`Steps.conditionals`,
  built by the kernel where both assumptions are decided) is one `Origin.sufficient` fact, which
  plain `BY` uses and `ONLY` drops;
* in the continuation, `x < y` and `y < x + d` are two `Origin.assumed` facts, keyed `component 14`
  and `component 15`, which plain `BY` uses and `ONLY` drops. No citation names them.

The one-assumption step keeps its own projection, key (`FactRef.assumed`, the unit of `F`) and
exact checker (`missingSecond_shape`), and the kernel's list reading is conservative over it
(`Steps.Tree.sufficesComponents_singleton`). Plain `BY` on both sides is read under
`LeafPolicy.sequent`.

Fixtures:

* **Certified** (`proof`, `gap`): each leaf from exactly its usable facts, with its own
  certificate and LRAT refutation. The justification's obligation is the named step's
  (`justification_obligation`), so the named fixture's refutation checks it; the continuation's is
  not (`continuation_differs`). `scopes` shows that the justification has exactly one fact of the
  step and the continuation exactly two, one per assumption.
* **Keys** (`keys`, `twice_keys`, `stable_keys`): the two assumptions have distinct keys, distinct
  from the conclusion's unit and from the one-assumption key; two steps with the same assumptions
  have four distinct keys; editing a later leaf keeps them.
* **Discriminating, refuted in Lean by a valuation** (`d`, `x`, `y`; `flag = FALSE`): an omitted
  assumption (`missingSecond_invalid`, `missingFirst_invalid`), a justification without either
  hypothesis (`justificationLower_invalid`, `justificationUpper_invalid`), an assumption leaking
  into the justification (`leakFirst_invalid`, `leakSecond_invalid`), `ONLY`
  (`onlyJustification_invalid`, `onlyQed_invalid`, `nestedOnly_invalid`) and a sibling step
  (`sibling_invalid`).
* **Mis-keyed resolutions, refused** (`Error.selection`): a front-end result with an assumption
  omitted from the step or from a leaf's usable facts, a component under another key (the
  conclusion's unit, the one-assumption key `assumed`), a shared key, or a component reported in
  the justification. The adapter never drops a discrepancy to reconcile a selection.
* **Reordered**: the obligations follow the source order of the assumptions, and are not
  normalised to the original order (`reordered_differs`); keys only gate selection, so swapping
  them between the step's assumptions changes no obligation (`swapped_keys`).
* **Refused, not weakened**: the default policy (`Error.status`), a plain sibling
  (`Error.status`), an undecided assumption (`Error.premise`), `NEW` beside an ordinary assumption
  (`unsupportedSuffices`), a labelled assumption (`unsupportedLabel`), and a structured proof
  under `prepareLeafWith` (`structuredProof`).
-/

namespace Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples

open Silmaril.Logic.Temporal.TLA
open Smt.Integer Smt.Integer.Leaf DataElab DataElab.Tagged Resolution
open ProofFrontEnd (FactRef ProfiledProof)
open LeafScope (Origin Citation LeafPolicy)
open Silmaril.Logic.Smt.DPLLT (Arith.checkClause Clause)
open Silmaril.Logic.SAT (LRAT.check)
open Integer.Steps.Examples (quoteResolved refusedEdits leafRefusal)
open Integer.SequentSuffices.Examples renaming refusalWith → refusal
open Integer.SequentAssumptions.Examples (invalid_at leafAt)

universe u

meta section

/-- The proof of `Gap` with the unnamed step, its justification and its `QED`. -/
public def componentsProof : String :=
  "<1> SUFFICES ASSUME x < y, y < x + d PROVE flag\n" ++
    "  BY Gap!Lower, Gap!Upper, Width\n<1> QED BY Width, Small"
public def stepLine : String := "<1> SUFFICES ASSUME x < y, y < x + d PROVE flag\n"
public def plainLine : String := "  BY Gap!Lower, Gap!Upper, Width\n"
public def plainQed : String := "<1> QED BY Width, Small"

/-- `Gap` with `componentsProof`, then `edits`. -/
public def withComponents (edits : List (String × String)) : List (String × String) :=
  Integer.Suffices.Examples.withProof componentsProof edits

/-- `Gap` whose proof is `proof`. -/
public def withWhole (proof : String) : List (String × String) :=
  Integer.Suffices.Examples.withProof proof []

/-- The step inside the proof of `<1>1`, then a sibling step `<1>2`. -/
public def siblingProof (sibling : String) : String :=
  "<1>1. flag\n  <2> SUFFICES ASSUME x < y, y < x + d PROVE flag\n" ++
    "    BY Gap!Lower, Gap!Upper, Width\n  <2> QED BY Width, Small\n" ++
    "<1>2. flag\n  " ++ sibling ++ "\n<1> QED BY ONLY <1>2"

end

set_option maxRecDepth 8192

/-! ## The proof as the shared front end resolves it -/

@[expose] public def resolved : Profile.ResolvedProof :=
  by_elab (quoteResolved Integer.Leaf.Examples.source (withComponents []))

/-- The step's keys, in source order: those of its assumptions, from the front end's result. -/
@[expose] public def keysOf : ProfiledProof Term → List Nat
  | .sufficesComponents _ premises _ _ _ => premises.map (·.1)
  | _ => []

/-- Both assumptions reach the client, lowered separately, each with its own key: its projected
unit, distinct from the other's and from `F`'s (`16`). The justification sees the sequent
(`FactRef.sufficient 16`) and no component; `QED` sees both components and not the sequent, nor
the one-assumption key `assumed 16`. Both leaves are plain `BY`. -/
public theorem keys : (match resolved.proof with
    | .sufficesComponents unit premises _ (.leaf justStatus justUsable)
        (.leaf qedStatus qedUsable) =>
      some (unit == 16 && premises.map (·.1) == [14, 15] &&
        justStatus == .byFacts false [.hypothesis "Lower", .hypothesis "Upper", .assumption 1] [] &&
        qedStatus == .byFacts false [.assumption 1, .assumption 2] [] &&
        justUsable.filter (fun | .sufficient _ | .component _ | .assumed _ => true | _ => false) ==
          [.sufficient 16] &&
        qedUsable.filter (fun | .sufficient _ | .component _ | .assumed _ => true | _ => false) ==
          [.component 14, .component 15])
    | _ => none) = some true := by
  decide +kernel

/-- The default reads `BY ONLY` alone, and `LeafPolicy.sufficient` reads plain `BY` only where a
`SUFFICES` assertion is usable: neither reads `QED`, whose usable context is the components. -/
example : refusal .byOnly resolved =
    some (.status (.byFacts false [.hypothesis "Lower", .hypothesis "Upper", .assumption 1] [])) := by
  decide +kernel
example : refusal .sufficient resolved =
    some (.status (.byFacts false [.assumption 1, .assumption 2] [])) := by
  decide +kernel

/-- The typed proof, under `LeafPolicy.sequent`. -/
@[expose] public def proof : Steps.Proof :=
  (Profile.toProofWith .sequent resolved).toOption.get (by decide +kernel)

public theorem same_statement : proof.statement = Integer.Leaf.Examples.leaf.statement := by rfl

/-- The step's two assumptions and conclusion, lowered separately by the front end. -/
@[expose] public def first : Term :=
  match proof.tree with
  | .sufficesComponents [first, _] _ _ _ => first
  | _ => .boolean false

@[expose] public def second : Term :=
  match proof.tree with
  | .sufficesComponents [_, second] _ _ _ => second
  | _ => .boolean false

@[expose] public def conclusion : Term :=
  match proof.tree with
  | .sufficesComponents _ conclusion _ _ => conclusion
  | _ => .boolean false

/-- The tree is the unnamed components cut over both assumptions, with plain leaves. -/
public theorem tree_shape : (match proof.tree with
    | .sufficesComponents premises conclusion (.plain _) (.plain _) => some (premises, conclusion)
    | _ => none) = some ([first, second], conclusion) := by
  rfl

/-- The same terms as the named step's. -/
example : first = SequentAssumptions.Examples.first ∧ second = SequentAssumptions.Examples.second ∧
    conclusion = SequentAssumptions.Examples.conclusion := ⟨rfl, rfl, rfl⟩

/-- Both assumptions are decided over the context before the step, so the conditional is a fact
of the justification. -/
public theorem decided : [first, second].all (Steps.decides proof.statement) = true := by
  decide +kernel

example : proof.scoped.length = 2 := by decide +kernel

@[expose] public def justificationLeaf : Scoped := proof.scoped[0]'(by decide +kernel)
@[expose] public def continuationLeaf : Scoped := proof.scoped[1]'(by decide +kernel)

public theorem scoped_eq : proof.scoped = [justificationLeaf, continuationLeaf] := by rfl

example : justificationLeaf.only = false ∧ continuationLeaf.only = false := by decide +kernel

/-- The justification's statement is the kernel's: the context and the conditional. -/
public theorem justification_scope : justificationLeaf.statement =
    Steps.assumingComponents proof.statement [first, second] conclusion := by
  rfl

/-- The continuation's statement is the kernel's: the context and each assumption, proving `F`. -/
public theorem continuation_scope : continuationLeaf.statement =
    Steps.openingComponents proof.statement [first, second] conclusion := by
  rfl

/-- The usable facts: no citation of the step on either side, the conditional in the
justification, and the two components, in source order, in `QED`. -/
public theorem usable :
    justificationLeaf.citations = [.hypothesis "Gap" "Lower", .hypothesis "Gap" "Upper",
      .assumption "Width"] ∧
    justificationLeaf.usable.map (·.origin) =
      [.assumption (some "Width"), .domain, .domain, .domain, .hypothesis (some "Lower"),
        .hypothesis (some "Upper"), .sufficient] ∧
    continuationLeaf.citations = [.assumption "Width", .assumption "Small"] ∧
    continuationLeaf.usable.map (·.origin) =
      [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain, .domain,
        .assumed, .assumed] := by
  decide +kernel

/-- The justification's fact is the curried conditional `H₁ => (H₂ => F)`; `QED`'s are `H₁` and
`H₂`, in that order, and it proves `F`. -/
public theorem meanings :
    justificationLeaf.usable.getLast?.map (·.term) =
      some (Steps.conditional first (Steps.conditional second conclusion)) ∧
    (continuationLeaf.usable.drop 5).map (·.term) = [first, second] ∧
    continuationLeaf.statement.goal = conclusion := ⟨rfl, rfl, rfl⟩

/-- The justification has exactly one fact of the step, the conditional, and no assumption; the
continuation exactly two, one per assumption, and neither the conditional nor a conjunction. -/
public theorem scopes :
    justificationLeaf.statement.facts.length = proof.statement.facts.length + 1 ∧
    justificationLeaf.statement.facts.all (·.origin != .assumed) = true ∧
    continuationLeaf.statement.facts.length = proof.statement.facts.length + 2 ∧
    (continuationLeaf.statement.facts.drop proof.statement.facts.length).map (·.origin) =
      [.assumed, .assumed] ∧
    continuationLeaf.statement.facts.all (·.origin != .sufficient) = true := by
  decide +kernel

/-! ## Certificates, bound to each leaf's obligation -/

/-- The justification's obligation is the named step's: only the conditional's origin differs. -/
public theorem justification_obligation :
    justificationLeaf.obligation = SequentAssumptions.Examples.justificationLeaf.obligation := by
  rfl

/-- Leaves with one obligation are admitted alike (`Scoped.admit` reads only the obligation), so
leaves admitted to different CNFs have different obligations. -/
public theorem obligation_ne {a b : Scoped}
    (h : a.admit.toOption.map (·.encoding.cnf) ≠ b.admit.toOption.map (·.encoding.cnf)) :
    a.obligation ≠ b.obligation :=
  fun same => h (by unfold Scoped.admit; rw [same])

/-- The continuation's is not: two component facts, not the one conjunction. -/
public theorem continuation_differs :
    continuationLeaf.obligation ≠ SequentAssumptions.Examples.continuationLeaf.obligation :=
  obligation_ne (by decide +kernel)

@[expose] public def justificationAdmitted : Admitted :=
  justificationLeaf.admit.toOption.get (by decide +kernel)
@[expose] public def continuationAdmitted : Admitted :=
  continuationLeaf.admit.toOption.get (by decide +kernel)

public theorem justification_admit : justificationLeaf.admit = .ok justificationAdmitted :=
  Integer.Steps.Examples.ok_get _
public theorem continuation_admit : continuationLeaf.admit = .ok continuationAdmitted :=
  Integer.Steps.Examples.ok_get _

/-- The named step's justification CNF: variables `1`, `2` and `3` are `x < y`, `flag` and
`y < x + d`; `4` and `5` name `Gap!Lower` and `Gap!Upper`; `6` names `y < x + d => flag` and `7`
the conditional; the last clause is the negated goal. -/
public theorem justification_cnf : justificationAdmitted.encoding.cnf =
    SequentAssumptions.Examples.justificationAdmitted.encoding.cnf := by
  decide +kernel

/-- Variable `1` is `d ≤ 1`, `2` and `3` the two assumptions, each a unit of its own, `4` `flag`;
the last clause is the negated goal. -/
public theorem continuation_cnf : continuationAdmitted.encoding.cnf = [[1], [2], [3], [-4]] := by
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

/-- The named step's refutation of the same CNF. -/
@[expose] public def justificationRefutation : List Silmaril.Logic.SAT.LRAT.Step :=
  SequentAssumptions.Examples.justificationRefutation

/-- `d ≤ 1` (1) and both components (2, 3) are units; the lemma (5) is then falsified. -/
@[expose] public def continuationRefutation : List Silmaril.Logic.SAT.LRAT.Step :=
  [.add 6 [] [1, 2, 3, 5]]

public theorem justification_refutation_checks :
    LRAT.check justificationCertificate.input.cnf justificationRefutation = true := by
  decide +kernel

public theorem continuation_refutation_checks :
    LRAT.check continuationCertificate.input.cnf continuationRefutation = true := by
  decide +kernel

/-- The justification: the domains, `Width`, both hypotheses and the conditional entail `flag`. -/
public theorem justification_valid (policy : Policy.{u}) : justificationLeaf.Valid policy :=
  justificationCertificate.valid_of_lrat (fun _ hC => nomatch hC)
    justificationRefutation justification_refutation_checks policy

/-- `QED`: `Width`, `Small`, the domains and both components entail `F`. -/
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

/-- The parsed theorem, by the components cut, from evidence for both leaves. -/
public theorem gap (policy : Policy.{u}) : proof.Valid policy :=
  Steps.Proof.valid_of_scopedEvidence evidence policy

/-- The same, from the two leaf judgments and the components cut alone. -/
example (policy : Policy.{u}) : proof.statement.obligation.Valid policy :=
  Steps.Statement.valid_of_sufficesComponents (premises := [first, second])
    (conclusion := conclusion)
    (justification_scope ▸ Scoped.valid_statement (justification_valid policy))
    (continuation_scope ▸ Scoped.valid_statement (continuation_valid policy))

/-! ## Keys -/

/-- Two unnamed steps with the same assumptions, one after the other: four distinct keys, and
`QED` sees all four components, which the client reads, one fact each. -/
@[expose] public def twice : Profile.ResolvedProof :=
  by_elab (quoteResolved Integer.Leaf.Examples.source (withComponents
    [(plainQed, stepLine ++ "  BY Width, Small\n" ++ plainQed)]))

public theorem twice_keys : (match twice.proof with
    | .sufficesComponents _ outer _ _ (.sufficesComponents _ inner _ _ (.leaf _ usable)) =>
      some (outer.map (·.1), inner.map (·.1),
        usable.filter (fun | .component _ => true | _ => false))
    | _ => none) = some ([14, 15], [17, 18],
      [.component 14, .component 15, .component 17, .component 18]) := by
  decide +kernel

example : ((Profile.toProofWith .sequent twice).toOption.bind (·.scoped[2]?)).map
    (fun leaf => leaf.usable.filter (·.origin == .assumed) |>.length) = some 4 := by
  decide +kernel

/-- Editing a later leaf keeps the step's keys. -/
public theorem stable_keys : keysOf (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withComponents [(plainQed, "<1> QED BY Width, Small, Gap!Upper")])) :
      Profile.ResolvedProof).proof = keysOf resolved.proof := by
  decide +kernel

/-- Three assumptions get three keys. -/
example : keysOf (by_elab (quoteResolved Integer.Leaf.Examples.source (withComponents
    [("y < x + d PROVE", "y < x + d, d <= 1 PROVE")])) : Profile.ResolvedProof).proof =
    [14, 15, 16] := by
  decide +kernel

/-! ## Discriminating controls, refuted by a valuation

Each control is a leaf of a parsed proof whose obligation fails at an integer valuation of `d`,
`x` and `y` with `flag = FALSE` (`SequentAssumptions.Examples.invalid_at`). -/

/-! ### An omitted assumption -/

/-- The step without `y < x + d`: the one-assumption step, with its own contract. -/
@[expose] public def missingSecondResolved : Profile.ResolvedProof :=
  by_elab (quoteResolved Integer.Leaf.Examples.source
    (withComponents [("ASSUME x < y, y < x + d", "ASSUME x < y")]))

/-- It keeps the one-assumption projection and key: `FactRef.assumed`, keyed by `F`'s unit. -/
public theorem missingSecond_shape : (match missingSecondResolved.proof with
    | .sufficesSequent unit _ _ _ (.leaf _ usable) =>
      some (usable.contains (.assumed unit), usable.any (· matches .component _))
    | _ => none) = some (true, false) := by
  decide +kernel

@[expose] public def missingSecond : Scoped :=
  (leafAt (Profile.toProofWith .sequent missingSecondResolved) 1).get (by decide +kernel)

/-- With `x < y` alone, `QED` is invalid: `d = 1, x = 0, y = 1`. -/
public theorem missingSecond_invalid (policy : Policy.{u}) : ¬ missingSecond.Valid policy :=
  invalid_at (by decide +kernel) 1 0 1 (by decide +kernel) (by decide +kernel) policy

/-- The step without `x < y`. -/
@[expose] public def missingFirst : Scoped :=
  (leafAt (Profile.toProofWith .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withComponents [("ASSUME x < y, y < x + d", "ASSUME y < x + d")])))) 1).get
    (by decide +kernel)

/-- With `y < x + d` alone, `QED` is invalid: `d = 1, x = y = 0`. -/
public theorem missingFirst_invalid (policy : Policy.{u}) : ¬ missingFirst.Valid policy :=
  invalid_at (by decide +kernel) 1 0 0 (by decide +kernel) (by decide +kernel) policy

/-- The justification without `Gap!Upper`: a conditional that dropped `y < x + d` would prove
it. -/
@[expose] public def justificationLower : Scoped :=
  (leafAt (Profile.toProofWith .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withComponents [(plainLine, "  BY Gap!Lower, Width\n")])))) 0).get (by decide +kernel)

public theorem justificationLower_invalid (policy : Policy.{u}) :
    ¬ justificationLower.Valid policy :=
  invalid_at (by decide +kernel) 0 0 1 (by decide +kernel) (by decide +kernel) policy

/-- The justification without `Gap!Lower`: a conditional that dropped `x < y` would prove it. -/
@[expose] public def justificationUpper : Scoped :=
  (leafAt (Profile.toProofWith .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withComponents [(plainLine, "  BY Gap!Upper, Width\n")])))) 0).get (by decide +kernel)

public theorem justificationUpper_invalid (policy : Policy.{u}) :
    ¬ justificationUpper.Valid policy :=
  invalid_at (by decide +kernel) 0 1 0 (by decide +kernel) (by decide +kernel) policy

/-! ### An assumption leaking into the justification -/

/-- A step nested in the justification asserting `x < y`, by plain `BY`. -/
@[expose] public def leakFirst : Scoped :=
  (leafAt (Profile.toProofWith .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withComponents [(plainLine, "  <2>1. x < y\n    BY Width\n" ++
      "  <2> QED BY Gap!Lower, Gap!Upper, Width\n")])))) 0).get (by decide +kernel)

/-- Its only fact of the step is the conditional; `x < y` is no fact: invalid at
`d = 0, x = 1, y = 0`. -/
public theorem leakFirst_invalid (policy : Policy.{u}) : ¬ leakFirst.Valid policy :=
  invalid_at (by decide +kernel) 0 1 0 (by decide +kernel) (by decide +kernel) policy

@[expose] public def leakSecond : Scoped :=
  (leafAt (Profile.toProofWith .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withComponents [(plainLine, "  <2>1. y < x + d\n    BY Width\n" ++
      "  <2> QED BY Gap!Lower, Gap!Upper, Width\n")])))) 0).get (by decide +kernel)

/-- `y < x + d` is no fact either: invalid at `d = 0, x = 0, y = 1`. -/
public theorem leakSecond_invalid (policy : Policy.{u}) : ¬ leakSecond.Valid policy :=
  invalid_at (by decide +kernel) 0 0 1 (by decide +kernel) (by decide +kernel) policy

example : [leakFirst, leakSecond].all (fun leaf =>
    leaf.statement.facts.length == proof.statement.facts.length + 1 &&
      leaf.statement.facts.getLast?.map (·.origin) == some .sufficient) := by
  decide +kernel

/-! ### `ONLY` drops the uncited facts of the step -/

@[expose] public def onlyJustification : Scoped :=
  (leafAt (Profile.toProofWith .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withComponents [(plainLine, "  BY ONLY Gap!Lower, Gap!Upper, Width\n")])))) 0).get
    (by decide +kernel)

example : (onlyJustification.statement.facts.any (·.origin == .sufficient),
    onlyJustification.usable.any (·.origin == .sufficient)) = (true, false) := by
  decide +kernel

/-- Invalid at `d = 2, x = 0, y = 1`. -/
public theorem onlyJustification_invalid (policy : Policy.{u}) :
    ¬ onlyJustification.Valid policy :=
  invalid_at (by decide +kernel) 2 0 1 (by decide +kernel) (by decide +kernel) policy

@[expose] public def onlyQed : Scoped :=
  (leafAt (Profile.toProofWith .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withComponents [(plainQed, "<1> QED BY ONLY Width, Small")])))) 1).get (by decide +kernel)

/-- Both components are in scope, and neither is usable. -/
example : ((onlyQed.statement.facts.filter (·.origin == .assumed)).length,
    onlyQed.usable.any (·.origin == .assumed)) = (2, false) := by
  decide +kernel

/-- Invalid at `d = 1, x = y = 0`. -/
public theorem onlyQed_invalid (policy : Policy.{u}) : ¬ onlyQed.Valid policy :=
  invalid_at (by decide +kernel) 1 0 0 (by decide +kernel) (by decide +kernel) policy

/-! ### Scope nesting and siblings -/

/-- A step nested in the continuation, by plain `BY`, has the continuation's obligation: both
components reach it. -/
example : (leafAt (Profile.toProofWith .sequent (by_elab (quoteResolved
    Integer.Leaf.Examples.source (withComponents
      [(plainQed, "<1>1. flag\n  BY Width, Small\n<1> QED BY ONLY <1>1")])))) 1).map
    (·.obligation) = some continuationLeaf.obligation := by
  rfl

/-- The same step under `ONLY`. -/
@[expose] public def nestedOnly : Scoped :=
  (leafAt (Profile.toProofWith .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withComponents [(plainQed, "<1>1. flag\n  BY ONLY Width, Small\n<1> QED BY ONLY <1>1")]))))
    1).get (by decide +kernel)

public theorem nestedOnly_invalid (policy : Policy.{u}) : ¬ nestedOnly.Valid policy :=
  invalid_at (by decide +kernel) 1 0 0 (by decide +kernel) (by decide +kernel) policy

/-- The step inside `<1>1`, then the sibling `<1>2. flag BY ONLY Width, Small`. -/
@[expose] public def siblingProof' : Except Profile.Error Steps.Proof :=
  Profile.toProofWith .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withWhole (siblingProof "BY ONLY Width, Small"))))

@[expose] public def sibling : Scoped := (leafAt siblingProof' 2).get (by decide +kernel)

/-- Inside `<1>1`, `QED` has the continuation's obligation; the sibling has no fact of the
step at all. -/
example : (leafAt siblingProof' 1).map (·.obligation) = some continuationLeaf.obligation := by
  rfl
example : sibling.statement.facts.all (fun fact => fact.origin != .assumed &&
    fact.origin != .sufficient) = true := by
  decide +kernel

/-- Invalid at `d = 1, x = y = 0`. -/
public theorem sibling_invalid (policy : Policy.{u}) : ¬ sibling.Valid policy :=
  invalid_at (by decide +kernel) 1 0 0 (by decide +kernel) (by decide +kernel) policy

/-- Plain `BY` in the sibling is refused: no fact of the step is in its scope, so no policy
reads it. The front end reports no component there either. -/
example : refusal .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withWhole (siblingProof "BY Width, Small")))) =
    some (.status (.byFacts false [.assumption 1, .assumption 2] [])) := by
  decide +kernel

/-! ## Mis-keyed resolutions, refused

The adapter checks the front end's usable facts against the facts it builds from the step, key
by key (`Profile.checkLeafWith`). Each control edits the quoted front-end result of `proof`. -/

/-- `resolved` with the step's keyed assumptions and its two leaves' usable facts edited. -/
@[expose] public def edited (premises : List (Nat × Term) → List (Nat × Term))
    (justification qed : List FactRef → List FactRef) : Profile.ResolvedProof :=
  { resolved with proof := match resolved.proof with
    | .sufficesComponents unit keyed conclusion (.leaf js ju) (.leaf qs qu) =>
      .sufficesComponents unit (premises keyed) conclusion (.leaf js (justification ju))
        (.leaf qs (qed qu))
    | other => other }

/-- Nothing edited: the same tree. -/
example : refusal .sequent (edited id id id) = none := by decide +kernel

/-- An assumption omitted from the step, while the front end reports its key usable. -/
example : refusal .sequent (edited (·.take 1) id id) = some .selection := by decide +kernel

/-- An assumption omitted from `QED`'s usable facts. -/
example : refusal .sequent (edited id id (·.erase (.component 15))) = some .selection := by
  decide +kernel

/-- A component reported under `F`'s unit, or under the one-assumption key. -/
example : refusal .sequent (edited id id (·.map fun ref =>
    if ref == .component 15 then .component 16 else ref)) = some .selection := by
  decide +kernel
example : refusal .sequent (edited id id (·.map fun ref =>
    if ref == .component 15 then .assumed 16 else ref)) = some .selection := by
  decide +kernel

/-- Two assumptions under one key. -/
example : refusal .sequent (edited (·.map fun (_, premise) => (14, premise)) id id) =
    some .selection := by
  decide +kernel

/-- A component reported in the justification. -/
example : refusal .sequent (edited id (· ++ [.component 14]) id) = some .selection := by
  decide +kernel

/-! ## Reordered assumptions -/

/-- `ASSUME y < x + d, x < y`: the tree follows the source order, keys `14` and `15` now naming
`y < x + d` and `x < y`. -/
@[expose] public def reordered : Steps.Proof :=
  (Profile.toProofWith .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withComponents [("ASSUME x < y, y < x + d", "ASSUME y < x + d, x < y")])))).toOption.get
    (by decide +kernel)

public theorem reordered_shape : (match reordered.tree with
    | .sufficesComponents premises _ _ _ => some premises
    | _ => none) = some [second, first] := by
  rfl

@[expose] public def reorderedJustification : Scoped := reordered.scoped[0]'(by decide +kernel)
@[expose] public def reorderedContinuation : Scoped := reordered.scoped[1]'(by decide +kernel)

/-- The client does not normalise the order: the conditional is `H₂ => (H₁ => F)`, so the
justification's obligation is not the original's and the original's evidence does not bind to
it; the continuation's components are `H₂`, then `H₁`. -/
public theorem reordered_differs :
    reorderedJustification.obligation ≠ justificationLeaf.obligation ∧
    reorderedJustification.usable.getLast?.map (·.term) =
      some (Steps.conditional second (Steps.conditional first conclusion)) ∧
    (reorderedContinuation.usable.drop 5).map (·.term) = [second, first] :=
  ⟨obligation_ne (by decide +kernel), rfl, rfl⟩

/-- Keys gate selection only. Swapping them between the step's two assumptions changes no
obligation: both components are usable together or not at all, since no citation names either. -/
public theorem swapped_keys : ((Profile.toProofWith .sequent (edited
    (fun | [(a, p), (b, q)] => [(b, p), (a, q)] | keyed => keyed) id id)).toOption.map
      (·.scoped.map (·.obligation))) = some (proof.scoped.map (·.obligation)) := by
  rfl

/-! ## The named step, for contrast -/

/-- With `<1>s.`, plain `QED` sees no component, and no policy reads it there: the continuation's
only fact of the step is the conjunction, which must be cited. -/
example : refusal (LeafPolicy.sequent.or .namedSufficient)
    (by_elab (quoteResolved Integer.Leaf.Examples.source
      (withComponents [("<1> SUFFICES", "<1>s. SUFFICES")]))) =
    some (.status (.byFacts false [.assumption 1, .assumption 2] [])) := by
  decide +kernel

/-! ## Refused, not weakened -/

/-- An assumption outside the typed fragment is not decided, whichever its position. -/
example : refusal .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withComponents [("ASSUME x < y, y < x + d", "ASSUME x * y < 3, y < x + d")]))) =
    some .premise := by
  decide +kernel
example : refusal .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withComponents [("ASSUME x < y, y < x + d", "ASSUME x < y, x * y < 3")]))) =
    some .premise := by
  decide +kernel

/-- `NEW` or a label beside an ordinary assumption stays refused. -/
example : (by_elab (refusedEdits Integer.Leaf.Examples.source
    (withComponents [("ASSUME x < y, y < x + d", "ASSUME x < y, NEW z \\in Int")])) : String) =
    "unsupportedSuffices 4" := rfl
example : (by_elab (refusedEdits Integer.Leaf.Examples.source
    (withComponents [("ASSUME x < y, y < x + d", "ASSUME x < y, B :: y < x + d")])) :
    String) =
    "Silmaril.Logic.Temporal.TLA.ProofFrontEnd.ProfileDiagnostic.frontEnd\n  (Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Diagnostic.unsupportedLabel 4 \"B\")" := rfl

/-- `prepareLeafWith` reads one leaf only. -/
example : (by_elab (leafRefusal Integer.Leaf.Examples.source (withComponents [])) : String) =
    "structuredProof 4" := rfl

end Silmaril.ProofFormats.TLA.Integer.SequentComponents.Examples
