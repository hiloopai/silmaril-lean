module

public import Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples
public import Silmaril.ProofFormats.TLA.Integer.MixedHave.Counterexample
public meta import Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples
import Silmaril.Logic.Temporal.TLA.LeafScope.Thms
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
public meta import Lean

/-! # A named `<n>l. SUFFICES ASSUME H PROVE F`, whose name changes meaning at the step

The theorem `Gap` of `Integer.Leaf.Examples`, whose goal is `flag`, with this proof in place of
its leaf:

```
<1>s. SUFFICES ASSUME x < y PROVE flag
  BY ONLY <1>s, Gap!Lower
<1> QED BY ONLY <1>s, Gap!Upper, Width, Small
```

**Reference audit** (pinned tlapm `290e5f0`, accepted archive `9483aa49…`, `-N --printallobs`,
and the backends, whose printed obligations expand `<1>s`; TLA+2 §§7.4.4, 7.6.2;
`tests/semantics/tla-sequent-scope/check.py` repeats it). The label's meaning was read on each
side of the step separately, not carried over from the named `SUFFICES F` of
`NamedSuffices.Examples`:

* **Justification** (the step's proof; goal `flag`). The sequent `ASSUME x < y PROVE flag` is
  visible uncited, as for the unnamed step, and `ONLY` drops it. `<1>s` denotes the sequent:
  the backends expand it to `ASSUME x < y PROVE flag`, and `BY ONLY <1>s` proves `x < y => flag`
  but not `x < y`. `x < y` is not a fact. A proof nested in the justification sees the same.
* **Continuation** (the rest of the block; goal `flag`). `<1>s` denotes `H`: the backends expand
  it to `x < y`, and `BY ONLY <1>s` proves `x < y`. Unlike the unnamed step, `H` is **not**
  visible uncited: plain `QED BY Gap!Upper, Width, Small` sees neither `H` nor `<1>s`, and is not
  proved. `USE <1>s` makes it usable at a plain leaf, `HIDE <1>s` after it revokes that, and
  `ONLY` ignores it. A block nested in the continuation sees `H` only when it cites `<1>s`.
* **After the block.** `<2>s` is not found (`Operator "<2>s" not found`).
* `HIDE <1>s` without an earlier `USE`, on either side, makes tlapm fail (`proof.Gen.set_expr`).

**What the client admits.** Only `ProofFrontEnd.prepareProofWith` projects the step
(`ProofFrontEnd.ProfiledProof.namedSufficesSequent`); `prepare` still refuses it. The adapter
gives `Steps.Tree.namedSufficesSequent`, the unnamed `SUFFICES ASSUME` cut with these origins
(`Steps.namedAssumingSequent_obligation`, `Steps.namedOpening_obligation`,
`Steps.Statement.valid_of_namedSufficesSequent`):

* in the justification, the conditional `H => F` (built by the kernel where `H` is decided) is an
  `Origin.namedSufficient 1 "s"` fact, which plain `BY` uses, `ONLY` drops, and `<1>s` cites
  (`FactRef.sufficient`, `Citation.namedSufficient`): the existing origin of a named
  `SUFFICES F` assertion;
* in the continuation, `H` is an `Origin.step 1 "s"` fact, which only `<1>s` cites
  (`FactRef.step`, `Citation.step`), as an ordinary labelled step and as `F` after a named
  `HAVE`.

Fixtures:

* **Cited** (`cited`, `cited_gap`). The proof above, under the default `Profile.toProof`. Both
  leaves have exactly the obligations of `SequentSuffices.Examples` (`cited_obligations`), so its
  evidence is transferred. `cited_usable` checks each leaf's citations and origins.
* **Plain justification** (`plain`, `plain_gap`). The justification as `BY Gap!Lower`, under
  `LeafPolicy.namedSufficient`; the same obligations. The default refuses it.
* **Nested.** A step nested in the justification citing `<1>s` has the justification's
  obligation; a step nested in the continuation citing `<1>s` has the continuation's.
* **Discriminating.** The two meanings of `<1>s` give different obligations
  (`meanings_differ`), and each leaf without `<1>s` is refuted in Lean:
  * `BY ONLY Gap!Lower` in the justification (`onlyJustification_invalid`, `x = 0, y = 1,
    flag = FALSE`);
  * `QED BY ONLY Gap!Upper, Width, Small` (`onlyQed_invalid`, `d = 1, x = y = 0, flag = FALSE`),
    and the same after `USE <1>s` (`usedOnly_invalid`).
* **Refused, not weakened.**
  * A plain `QED`, cited or not, `USE`d or not: no policy reads plain `BY` in the continuation
    (`Error.status`), and under a policy that reads it from an enclosing scope a `USE`d `<1>s`
    is not retained (`Error.selection`).
  * `<2>s` cited after its block: `stepNotInScope`.
  * `HIDE <1>s` in the justification: `Error.selection`.
  * `NEW` (alone or beside an ordinary assumption), a labelled assumption:
    `unsupportedSuffices`, `unsupportedLabel`; a reused label: `duplicateStepLabel`. Several
    ordinary assumptions are read (`SequentAssumptions.Examples`). `ProofFrontEnd.prepare`
    still refuses the step.
  * An assumption outside the typed fragment: `Error.premise`.
-/

namespace Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples

open Silmaril.Logic.Temporal.TLA
open Smt.Integer Smt.Integer.Leaf DataElab DataElab.Tagged Resolution
open ProofFrontEnd (FactRef ProfiledProof)
open LeafScope (Origin Citation LeafPolicy)
open Integer.Steps.Examples (quoteResolved refusedEdits)
open Integer.SequentSuffices.Examples (withSequent)
open Integer.NamedHave.Plain.Examples (evidenceOf)
open Integer.MixedHave.Examples (invalid_of_absent)
open Integer.SequentSuffices.Examples renaming refusalWith → refusal

universe u

meta section

/-- The cited justification and `QED`. -/
public def citedLine : String := "  BY ONLY <1>s, Gap!Lower\n"
public def citedQed : String := "<1> QED BY ONLY <1>s, Gap!Upper, Width, Small"

/-- `Gap` with the named `SUFFICES ASSUME` proof, then `edits`. -/
public def withNamed (edits : List (String × String)) : List (String × String) :=
  withSequent (("<1> SUFFICES", "<1>s. SUFFICES") :: ("  BY Gap!Lower\n", citedLine) ::
    ("<1> QED BY Gap!Upper, Width, Small", citedQed) :: edits)

end

set_option maxRecDepth 8192

/-! ## Cited: `<1>s` is the sequent, then `H` -/

@[expose] public def citedResolved : Profile.ResolvedProof :=
  by_elab (quoteResolved Integer.Leaf.Examples.source (withNamed []))

/-- In the justification `<1>s` resolves to the sequent (`FactRef.sufficient`), the fact the
unnamed form makes usable there; in `QED` it resolves to the step (`FactRef.step`), which is
`H`, and the sequent is not in scope. -/
example : (match citedResolved.proof with
    | .namedSufficesSequent name unit _ _ (.leaf justStatus justUsable)
        (.leaf qedStatus qedUsable) =>
      some (decide (name = ⟨1, "s"⟩) &&
        justStatus == .byFacts true [.sufficient unit, .hypothesis "Lower"] [] &&
        justUsable.contains (.sufficient unit) && !justUsable.contains (.step ⟨1, "s"⟩) &&
        qedStatus == .byFacts true
          [.step ⟨1, "s"⟩, .hypothesis "Upper", .assumption 1, .assumption 2] [] &&
        qedUsable.contains (.step ⟨1, "s"⟩) && !qedUsable.contains (.sufficient unit))
    | _ => none) = some true := by
  decide +kernel

/-- The typed proof, under the default policy. -/
@[expose] public def cited : Steps.Proof :=
  (Profile.toProof citedResolved).toOption.get (by decide +kernel)

public theorem cited_statement : cited.statement = Integer.Leaf.Examples.leaf.statement := by rfl

/-- The tree is the named cut, with `H` and `F` lowered separately. -/
example : (match cited.tree with
    | .namedSufficesSequent 1 "s" _ _ (.leaf _) (.leaf _) => true
    | _ => false) = true := by
  decide +kernel

/-- `H` and `F` are those of the unnamed step. -/
example : (match cited.tree with
    | .namedSufficesSequent _ _ premises conclusion _ _ =>
      some (premises, conclusion)
    | _ => none) =
    some ([SequentSuffices.Examples.premise], SequentSuffices.Examples.conclusion) := by
  rfl

@[expose] public def citedJustification : Scoped := cited.scoped[0]'(by decide +kernel)
@[expose] public def citedContinuation : Scoped := cited.scoped[1]'(by decide +kernel)

/-- Each leaf cites `<1>s` with the meaning tlapm gives it there: in the justification the
conditional, tagged `Origin.namedSufficient 1 "s"`, and in `QED` `H`, tagged `Origin.step 1 "s"`.
Neither leaf has the other's fact in scope. -/
public theorem cited_usable :
    citedJustification.citations = [.namedSufficient 1 "s", .hypothesis "Gap" "Lower"] ∧
    citedJustification.usable.map (·.origin) =
      [.domain, .domain, .domain, .hypothesis (some "Lower"), .namedSufficient 1 "s"] ∧
    citedJustification.statement.facts.all (·.origin != .step 1 "s") = true ∧
    citedContinuation.citations = [.step 1 "s", .hypothesis "Gap" "Upper",
      .assumption "Width", .assumption "Small"] ∧
    citedContinuation.usable.map (·.origin) =
      [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain, .domain,
        .hypothesis (some "Upper"), .step 1 "s"] ∧
    citedContinuation.statement.facts.all (·.origin != .namedSufficient 1 "s") = true := by
  decide +kernel

/-- The justification's `<1>s` is the conditional `H => F`; `QED`'s is `H`, and proves `F`. -/
public theorem cited_meanings :
    citedJustification.usable.getLast?.map (·.term) =
      some (Steps.conditional SequentSuffices.Examples.premise
        SequentSuffices.Examples.conclusion) ∧
    citedContinuation.usable.getLast?.map (·.term) = some SequentSuffices.Examples.premise ∧
    citedContinuation.statement.goal = SequentSuffices.Examples.conclusion := ⟨rfl, rfl, rfl⟩

/-- The two meanings are different facts, so the two leaves cannot share a reading of `<1>s`. -/
public theorem meanings_differ :
    Steps.conditional SequentSuffices.Examples.premise SequentSuffices.Examples.conclusion ≠
      SequentSuffices.Examples.premise := by
  intro same
  have := congrArg sizeOf same
  simp [Steps.conditional] at this
  omega

/-- Both leaves have the obligations of the unnamed proof of `SequentSuffices.Examples`. -/
public theorem cited_obligations :
    cited.scoped.map (·.obligation) =
      SequentSuffices.Examples.proof.scoped.map (·.obligation) := by
  rfl

/-- The parsed theorem, by the named cut, from the transferred evidence. -/
public theorem cited_gap (policy : Policy.{u}) : cited.Valid policy :=
  Steps.Proof.valid_of_scopedEvidence
    (evidenceOf cited_obligations SequentSuffices.Examples.evidence) policy

/-- The same, from the two leaf judgments and the named cut alone. -/
example (policy : Policy.{u}) : cited.statement.obligation.Valid policy :=
  Steps.Statement.valid_of_namedSufficesSequent (level := 1) (label := "s")
    (premises := [SequentSuffices.Examples.premise])
    (conclusion := SequentSuffices.Examples.conclusion)
    (Steps.namedAssumingSequent_obligation ▸
      Scoped.valid_statement (SequentSuffices.Examples.justification_valid policy))
    (Steps.namedOpening_obligation ▸
      Scoped.valid_statement (SequentSuffices.Examples.continuation_valid policy))

/-! ## Plain justification: `BY Gap!Lower` -/

@[expose] public def plainResolved : Profile.ResolvedProof :=
  by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [(citedLine, "  BY Gap!Lower\n")]))

@[expose] public def plain : Steps.Proof :=
  (Profile.toProofWith .namedSufficient plainResolved).toOption.get (by decide +kernel)

/-- The sequent is usable uncited, as in the unnamed form; no citation is added for it. -/
example : (plain.scoped[0]?).map (fun leaf => (leaf.only, leaf.citations,
    leaf.usable.getLast?.map (·.origin))) =
    some (false, [.hypothesis "Gap" "Lower"], some (.namedSufficient 1 "s")) := by
  decide +kernel

public theorem plain_obligations :
    plain.scoped.map (·.obligation) =
      SequentSuffices.Examples.proof.scoped.map (·.obligation) := by
  rfl

public theorem plain_gap (policy : Policy.{u}) : plain.Valid policy :=
  Steps.Proof.valid_of_scopedEvidence
    (evidenceOf plain_obligations SequentSuffices.Examples.evidence) policy

/-- The default and the unnamed forms' policies do not read the plain justification. -/
example : [LeafPolicy.byOnly, .sufficient, .sequent].all (fun policy =>
    refusal policy plainResolved ==
      some (.status (.byFacts false [.hypothesis "Lower"] []))) := by
  decide +kernel

/-! ## Nested proofs inherit each side's meaning -/

/-- A step nested in the justification citing `<1>s` has the justification's obligation. -/
@[expose] public def nestedJustification : Steps.Proof :=
  (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [(citedLine,
      "  <2>1. flag\n    BY ONLY <1>s, Gap!Lower\n  <2> QED BY ONLY <2>1\n")]))))
    |>.toOption.get (by decide +kernel)

example : (nestedJustification.scoped[0]?).map (·.obligation) =
    some citedJustification.obligation := by
  rfl

/-- A step nested in the continuation citing `<1>s` has the continuation's obligation. -/
@[expose] public def nestedContinuation : Steps.Proof :=
  (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [(citedQed, "<1>1. flag\n  <2>1. flag\n    BY ONLY <1>s, Gap!Upper, Width, Small\n" ++
      "  <2> QED BY ONLY <2>1\n<1> QED BY ONLY <1>1")]))))
    |>.toOption.get (by decide +kernel)

example : (nestedContinuation.scoped[1]?).map (fun leaf => (leaf.citations, leaf.obligation)) =
    some (citedContinuation.citations, citedContinuation.obligation) := by
  rfl

/-! ## Without `<1>s`: refuted leaves -/

/-- `BY ONLY Gap!Lower` in the justification: the sequent is in scope but dropped. -/
@[expose] public def onlyJustification : Steps.Proof :=
  (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [(citedLine, "  BY ONLY Gap!Lower\n")]))))
    |>.toOption.get (by decide +kernel)

@[expose] public def onlyJustificationLeaf : Scoped :=
  onlyJustification.scoped[0]'(by decide +kernel)

example : (onlyJustificationLeaf.statement.facts.any (·.origin == .namedSufficient 1 "s"),
    onlyJustificationLeaf.usable.map (·.origin)) =
    (true, [.domain, .domain, .domain, .hypothesis (some "Lower")]) := by
  decide +kernel

@[expose] public def onlyJustificationAdmitted : Admitted :=
  onlyJustificationLeaf.admit.toOption.get (by decide +kernel)

public theorem onlyJustification_admit :
    onlyJustificationLeaf.admit = .ok onlyJustificationAdmitted :=
  Integer.Steps.Examples.ok_get _

/-- The leaf declares `x` and `y` as integers and `flag` as a Boolean. -/
example : onlyJustificationAdmitted.problem.context.map (·.2) = [.int, .int, .bool] := by
  decide +kernel

/-- `x = 0`, `y = 1`: `y` is the second declared constant. -/
@[expose] public def counterInts (id : BindingId) : Int :=
  if some id = (onlyJustificationAdmitted.problem.context[1]?).map (·.1) then 1 else 0

/-- `flag = FALSE`. -/
@[expose] public def counterBools (_ : BindingId) : Bool := false

public theorem counter_sorted : ∀ q ∈ onlyJustificationAdmitted.problem.context,
    q.2 = .bool → (q.1, Kind.int) ∉ onlyJustificationAdmitted.problem.context := by
  decide +kernel

public theorem counter_sat : (onlyJustificationAdmitted.problem.assertions.all fun φ =>
    (assignmentModel onlyJustificationAdmitted.problem.context counterInts counterBools).eval φ) =
    true := by
  decide +kernel

/-- Not vacuous: with `y = 0` as well, `Gap!Lower` fails. -/
example : (onlyJustificationAdmitted.problem.assertions.all fun φ =>
    (assignmentModel onlyJustificationAdmitted.problem.context (fun _ => 0) counterBools).eval φ) =
    false := by
  decide +kernel

/-- Without the sequent the justification is invalid: `x = 0, y = 1, flag = FALSE`. -/
public theorem onlyJustification_invalid (policy : Policy.{u}) :
    ¬ onlyJustificationLeaf.Valid policy :=
  Scoped.not_valid_of_assignment onlyJustification_admit counter_sorted
    fun φ member => List.all_eq_true.mp counter_sat φ member

/-- `QED BY ONLY Gap!Upper, Width, Small`: `H` is in scope but not cited. -/
@[expose] public def onlyQed : Steps.Proof :=
  (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [(citedQed, "<1> QED BY ONLY Gap!Upper, Width, Small")]))))
    |>.toOption.get (by decide +kernel)

example : (onlyQed.scoped[1]?).map (fun leaf =>
    (leaf.statement.facts.any (·.origin == .step 1 "s"), leaf.usable.any (·.origin == .step 1 "s")))
    = some (true, false) := by
  decide +kernel

/-- Without `H` the continuation is invalid: `d = 1, x = y = 0, flag = FALSE`. -/
public theorem onlyQed_invalid (policy : Policy.{u}) :
    ¬ (onlyQed.scoped[1]'(by decide +kernel)).Valid policy :=
  invalid_of_absent (by rfl) policy

/-- `USE <1>s` then `BY ONLY` without it: `ONLY` ignores the `USE`. -/
@[expose] public def usedOnly : Steps.Proof :=
  (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [(citedQed, "<1> USE <1>s\n<1> QED BY ONLY Gap!Upper, Width, Small")]))))
    |>.toOption.get (by decide +kernel)

public theorem usedOnly_invalid (policy : Policy.{u}) :
    ¬ (usedOnly.scoped[1]'(by decide +kernel)).Valid policy :=
  invalid_of_absent (by rfl) policy

/-! ## Refused, not weakened -/

/-- A plain `QED`, uncited, cited or after `USE <1>s`: no policy reads plain `BY` in the
continuation, where the only fact of the step is `H`, which must be cited. -/
example : [LeafPolicy.byOnly, .sufficient, .sequent, .had, .namedHad, .namedSufficient].all
    (fun policy => refusal policy (by_elab (quoteResolved Integer.Leaf.Examples.source
      (withNamed [(citedQed, "<1> QED BY Gap!Upper, Width, Small")]))) ==
      some (.status (.byFacts false [.hypothesis "Upper", .assumption 1, .assumption 2] []))) := by
  decide +kernel
example : refusal .namedSufficient (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [(citedQed, "<1> QED BY <1>s, Gap!Upper, Width, Small")]))) =
    some (.status (.byFacts false [.step ⟨1, "s"⟩, .hypothesis "Upper", .assumption 1,
      .assumption 2] [])) := by
  decide +kernel
example : refusal .namedSufficient (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [(citedQed, "<1> USE <1>s\n<1> QED BY Gap!Upper, Width, Small")]))) =
    some (.status (.byFacts false [.hypothesis "Upper", .assumption 1, .assumption 2] [])) := by
  decide +kernel

/-- Inside the justification of an enclosing unnamed `SUFFICES F`, `LeafPolicy.sufficient`
reads plain `BY`; there a `USE`d `<2>s` is not retained, so the plain leaf is refused. -/
example : refusal .sufficient (by_elab (quoteResolved Integer.Leaf.Examples.source
    (Integer.Suffices.Examples.withProof
      ("<1> SUFFICES flag\n  <2>s. SUFFICES ASSUME x < y PROVE flag\n" ++
        "    BY ONLY <2>s, Gap!Lower\n  <2> USE <2>s\n  <2> QED BY Gap!Upper, Width, Small\n" ++
        "<1> QED BY ONLY Gap!Lower") []))) = some .selection := by
  decide +kernel

/-- `<2>s` after its block is not in scope. -/
example : (by_elab (refusedEdits Integer.Leaf.Examples.source
    (Integer.Suffices.Examples.withProof
      ("<1>1. flag\n  <2>s. SUFFICES ASSUME x < y PROVE flag\n" ++
        "    BY ONLY <2>s, Gap!Lower\n  <2> QED BY ONLY <2>s, Gap!Upper, Width, Small\n" ++
        "<1> QED BY ONLY <1>1, <2>s") [])) : String) = "stepNotInScope <2>s" := rfl

/-- `HIDE <1>s` in the justification: the front end drops the sequent and the plain selection
keeps it. -/
example : refusal .namedSufficient (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [(citedLine, "  <2> USE <1>s\n  <2> HIDE <1>s\n  <2> QED BY Gap!Lower\n")]))) =
    some .selection := by
  decide +kernel

/-- An assumption outside the typed fragment is not decided. -/
example : refusal .byOnly (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [("ASSUME x < y", "ASSUME x * y < 3")]))) = some .premise := by
  decide +kernel

/-- `NEW`, alone or beside ordinary assumptions, and a labelled assumption stay refused, and so
does a reused label. Several ordinary assumptions are read (`SequentAssumptions.Examples`).
(`ProofFrontEnd.prepare` refuses the named step itself: `ProofFrontEnd/Examples.lean`.) -/
example : (by_elab (refusedEdits Integer.Leaf.Examples.source
    (withNamed [("ASSUME x < y", "ASSUME NEW z \\in Int, x < y")])) : String) =
    "unsupportedSuffices 4" := rfl
example : (by_elab (refusedEdits Integer.Leaf.Examples.source
    (withNamed [("ASSUME x < y", "ASSUME x < y, NEW z \\in Int")])) : String) =
    "unsupportedSuffices 4" := rfl
example : (by_elab (refusedEdits Integer.Leaf.Examples.source
    (withNamed [("ASSUME x < y", "ASSUME A :: x < y")])) : String) =
    "Silmaril.Logic.Temporal.TLA.ProofFrontEnd.ProfileDiagnostic.frontEnd\n  (Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Diagnostic.unsupportedLabel 4 \"A\")" := rfl
example : (by_elab (refusedEdits Integer.Leaf.Examples.source
    (withNamed [(citedQed, "<1>s. flag\n  BY ONLY Gap!Lower\n" ++ citedQed)])) : String) =
    "duplicateStepLabel <1>s" := rfl

end Silmaril.ProofFormats.TLA.Integer.NamedSequentSuffices.Examples
