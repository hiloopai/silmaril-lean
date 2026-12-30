module

public import Silmaril.ProofFormats.TLA.Integer.PlainSuffices.Examples
public import Silmaril.ProofFormats.TLA.Integer.MixedHave.Counterexample
public meta import Silmaril.ProofFormats.TLA.Integer.PlainSuffices.Examples
import Silmaril.Logic.LinArith.Integer.Thms
import Silmaril.Logic.SAT.LRAT.Thms
import Silmaril.Logic.Temporal.TLA.LeafScope.Thms
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
public meta import Lean

/-! # A named `<n>l. SUFFICES F`, whose name cites `F` in its own proof only

The theorem `Gap` of `Integer.Leaf.Examples`, whose goal is `flag`, with this proof in place of
its leaf:

```
<1>s. SUFFICES x + 1 <= y \/ flag
  BY ONLY <1>s, Gap!Upper, Width, Small
<1> QED BY ONLY Gap!Lower
```

**Reference audit** (pinned tlapm `290e5f0`, `-N --printallobs`, and the backends; TLA+2
§§7.4.4, 7.6.2; `tests/semantics/tla-suffices-scope/check.py` repeats it).

* In the step's proof, its justification, the goal is the current goal `flag` and `F`
  (`x + 1 <= y \/ flag`) is visible exactly as for an unnamed step: plain `BY` uses it uncited,
  and `ONLY` drops it. There `<1>s` denotes `F`: `BY ONLY <1>s` proves `F`, and the leaf above
  sees `F`, `Upper`, `Width` and `Small`. A proof nested in the justification sees and cites it
  too. `USE <1>s` adds nothing, and `ONLY` still drops it.
* In the rest of the block, whose goal is `F`, `<1>s` denotes the assumptions of `F`, of which
  there are none: tlapm expands it to `TRUE`, so `QED BY ONLY <1>s` is not proved. `F` is no
  fact there.
* Outside the block, `<1>s` is not found (tlapm stops with `Operator "<1>s" not found`).

So the citation never denotes the reduction sequent, and it denotes `F` only inside the
justification, where `F` is already visible.

**What the client admits.** Only `ProofFrontEnd.prepareProofWith` projects the step
(`ProofFrontEnd.ProfiledProof.namedSufficesFormula`); `prepare` still refuses it. The
justification is resolved as the unnamed step's, with `F` as `FactRef.sufficient`, and `<1>s`
also cites that fact there, as a named `CASE` cites its condition. In the rest of the block the
name is not in scope, so citing, `USE`ing or `HIDE`ing it there or later is
`stepNotInScope`: the client refuses the `TRUE` reading rather than modelling it. The adapter
gives the tree `Steps.Tree.namedSuffices`, which is the unnamed `SUFFICES F` cut with `F`
tagged `Origin.namedSufficient 1 "s"` (`Steps.namedAssuming_obligation`,
`Steps.Statement.valid_of_namedSuffices`). Only `Citation.namedSufficient 1 "s"` names that
origin (`LeafScope.names_namedSufficient`), and the adapter produces it only for a
`FactRef.sufficient` whose scope fact has that origin. `BY ONLY` leaves are read under every
policy. Plain `BY` in the justification is read only under `LeafPolicy.namedSufficient`
(`LeafScope.reads_namedSufficient`).

Fixtures:

* **Cited** (`cited`, `cited_gap`). The proof above, under the default `Profile.toProof`. Its
  two leaves have exactly the obligations of `PlainSuffices.Examples`' leaves
  (`cited_obligations`), so that evidence is transferred.
* **Plain** (`plain`, `plain_gap`). The justification is `BY Gap!Upper, Width, Small`, read
  under `LeafPolicy.namedSufficient`, with the same obligations. `LeafPolicy.byOnly` and
  `LeafPolicy.sufficient` refuse it (`Error.status`).
* **Nested.** A step nested in the justification cites `<1>s` and has the justification's
  obligation.
* **Without the fact.** The justification's leaf has the refuted `absent` obligation of
  `NamedHave.Plain.Examples` (`d = 1, x = y = 0, flag = FALSE`) when `<1>s` is dropped:
  * `BY ONLY Gap!Upper, Width, Small` (`only_invalid`);
  * `USE <1>s` then that `BY ONLY` (`usedOnly_invalid`).

  So `F` closes the leaf only where tlapm also sees it.
* **Refused, not weakened.**
  * `<1>s` cited or `USE`d after the step, and `<2>s` cited after its block, give
    `stepNotInScope`.
  * A plain `<1> QED` has no `SUFFICES` assertion in scope, so `Error.status`.
  * A `HIDE <1>s` in the justification, with or without a `USE` before it, makes the front end
    drop `F` while the kernel's plain selection keeps it, so `Error.selection`. tlapm hides
    `F` after `USE` and rejects a `HIDE` without one.
  * A named `SUFFICES ASSUME NEW … PROVE`, even with a single bounded `NEW` (which
    `ProofFrontEnd.prepare` reads), gives `unsupportedSuffices`, and a reused label gives
    `duplicateStepLabel`. A named `SUFFICES ASSUME H PROVE F` is read separately
    (`NamedSequentSuffices.Examples`).
-/

namespace Silmaril.ProofFormats.TLA.Integer.NamedSuffices.Examples

open Silmaril.Logic.Temporal.TLA
open Smt.Integer Smt.Integer.Leaf DataElab DataElab.Tagged Resolution
open ProofFrontEnd (FactRef ProfiledProof)
open LeafScope (Origin Citation LeafPolicy)
open Integer.Steps.Examples (quoteResolved refusedEdits)
open Integer.Suffices.Examples (withSuffices justificationLine)
open Integer.NamedHave.Plain.Examples (evidenceOf)
open Integer.MixedHave.Examples (invalid_of_absent)

universe u

meta section

/-- The cited justification. -/
public def citedLine : String := "  BY ONLY <1>s, Gap!Upper, Width, Small\n"

/-- `Gap` with the named `SUFFICES` proof, then `edits`. -/
public def withNamed (edits : List (String × String)) : List (String × String) :=
  withSuffices (("<1> SUFFICES", "<1>s. SUFFICES") :: (justificationLine, citedLine) :: edits)

end

set_option maxRecDepth 8192

/-- The client's refusal of a resolved proof under `policy`. -/
@[expose] public def refusal (policy : LeafPolicy) (r : Profile.ResolvedProof) :
    Option Profile.Error :=
  match Profile.toProofWith policy r with
  | .ok _ => none
  | .error e => some e

/-! ## Cited: `BY ONLY <1>s, …` -/

@[expose] public def citedResolved : Profile.ResolvedProof :=
  by_elab (quoteResolved Integer.Leaf.Examples.source (withNamed []))

/-- In the justification `<1>s` resolves to the step's `F` (`FactRef.sufficient`), the same fact
the unnamed form makes usable; `QED` does not see it. -/
example : (match citedResolved.proof with
    | .namedSufficesFormula name unit _ (.leaf justStatus justUsable) (.leaf _ qedUsable) =>
      some (decide (name = ⟨1, "s"⟩) &&
        justStatus == .byFacts true
          [.sufficient unit, .hypothesis "Upper", .assumption 1, .assumption 2] [] &&
        justUsable.contains (.sufficient unit) && !qedUsable.contains (.sufficient unit))
    | _ => none) = some true := by
  decide +kernel

/-- The typed proof, under the default policy. -/
@[expose] public def cited : Steps.Proof :=
  (Profile.toProof citedResolved).toOption.get (by decide +kernel)

public theorem cited_statement : cited.statement = Integer.Leaf.Examples.leaf.statement := by rfl

/-- The tree is the named cut. -/
example : (match cited.tree with
    | .namedSuffices 1 "s" _ (.leaf _) (.leaf _) => true
    | _ => false) = true := by
  decide +kernel

@[expose] public def citedJustification : Scoped := cited.scoped[0]'(by decide +kernel)

/-- The justification cites `F` by the step's name, and `F` is its last usable fact, tagged
`Origin.namedSufficient 1 "s"`. -/
public theorem cited_usable : citedJustification.only = true ∧
    citedJustification.citations = [.namedSufficient 1 "s", .hypothesis "Gap" "Upper",
      .assumption "Width", .assumption "Small"] ∧
    citedJustification.usable.map (·.origin) =
      [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain, .domain,
        .hypothesis (some "Upper"), .namedSufficient 1 "s"] := by
  decide +kernel

/-- Both leaves have the obligations of the plain unnamed proof of `PlainSuffices.Examples`. -/
public theorem cited_obligations :
    cited.scoped.map (·.obligation) = PlainSuffices.Examples.proof.scoped.map (·.obligation) := by
  rfl

/-- The parsed theorem, by the named cut, from the transferred evidence. -/
public theorem cited_gap (policy : Policy.{u}) : cited.Valid policy :=
  Steps.Proof.valid_of_scopedEvidence
    (evidenceOf cited_obligations PlainSuffices.Examples.evidence) policy

/-! ## Plain: `BY Gap!Upper, Width, Small` -/

@[expose] public def plainResolved : Profile.ResolvedProof :=
  by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [(citedLine, "  BY Gap!Upper, Width, Small\n")]))

@[expose] public def plain : Steps.Proof :=
  (Profile.toProofWith .namedSufficient plainResolved).toOption.get (by decide +kernel)

/-- `F` is usable uncited, as in the unnamed form; no citation is added for it. -/
example : (plain.scoped[0]?).map (fun leaf => (leaf.only, leaf.citations,
    leaf.usable.getLast?.map (·.origin))) =
    some (false, [.hypothesis "Gap" "Upper", .assumption "Width", .assumption "Small"],
      some (.namedSufficient 1 "s")) := by
  decide +kernel

public theorem plain_obligations :
    plain.scoped.map (·.obligation) = PlainSuffices.Examples.proof.scoped.map (·.obligation) := by
  rfl

public theorem plain_gap (policy : Policy.{u}) : plain.Valid policy :=
  Steps.Proof.valid_of_scopedEvidence
    (evidenceOf plain_obligations PlainSuffices.Examples.evidence) policy

/-- The default and the unnamed form's policy do not read the plain justification. -/
example : refusal .byOnly plainResolved =
    some (.status (.byFacts false [.hypothesis "Upper", .assumption 1, .assumption 2] [])) := by
  decide +kernel
example : refusal .sufficient plainResolved =
    some (.status (.byFacts false [.hypothesis "Upper", .assumption 1, .assumption 2] [])) := by
  decide +kernel

/-- Composed with `LeafPolicy.sufficient`, both forms are read, with the same obligations. -/
example : (Profile.toProofWith (LeafPolicy.sufficient.or .namedSufficient)
    plainResolved).toOption.map (·.scoped.map (·.obligation)) =
      some (plain.scoped.map (·.obligation)) := by
  rfl
example : (Profile.toProofWith (LeafPolicy.sufficient.or .namedSufficient)
    PlainSuffices.Examples.resolved).toOption.map (·.scoped.map (·.obligation)) =
      some (PlainSuffices.Examples.proof.scoped.map (·.obligation)) := by
  rfl

/-! ## Nested: a step of the justification cites `<1>s` -/

@[expose] public def nested : Steps.Proof :=
  (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [(citedLine,
      "  <2>1. flag\n    BY ONLY <1>s, Gap!Upper, Width, Small\n  <2> QED BY ONLY <2>1\n")]))))
    |>.toOption.get (by decide +kernel)

/-- The nested leaf has the justification's citation and obligation. -/
example : (nested.scoped[0]?).map (·.citations) = some citedJustification.citations := by
  decide +kernel
example : (nested.scoped[0]?).map (·.obligation) = some citedJustification.obligation := by
  rfl

/-! ## Without the fact -/

/-- `BY ONLY` without `<1>s`: `F` is in scope but dropped. -/
@[expose] public def only : Steps.Proof :=
  (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [(citedLine, "  BY ONLY Gap!Upper, Width, Small\n")]))))
    |>.toOption.get (by decide +kernel)

example : (only.scoped[0]?).map (fun leaf =>
    (leaf.statement.facts.any (·.origin == .namedSufficient 1 "s"),
      leaf.usable.any (·.origin == .namedSufficient 1 "s"))) = some (true, false) := by
  decide +kernel

public theorem only_invalid (policy : Policy.{u}) :
    ¬ (only.scoped[0]'(by decide +kernel)).Valid policy :=
  invalid_of_absent (by rfl) policy

/-- `USE <1>s` then `BY ONLY` without it: `ONLY` still drops `F`. -/
@[expose] public def usedOnly : Steps.Proof :=
  (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [(citedLine, "  <2> USE <1>s\n  <2> QED BY ONLY Gap!Upper, Width, Small\n")]))))
    |>.toOption.get (by decide +kernel)

public theorem usedOnly_invalid (policy : Policy.{u}) :
    ¬ (usedOnly.scoped[0]'(by decide +kernel)).Valid policy :=
  invalid_of_absent (by rfl) policy

/-- `USE <1>s` then plain `BY`: the `USE` adds nothing, the plain obligations. -/
example : (Profile.toProofWith .namedSufficient (by_elab (quoteResolved
    Integer.Leaf.Examples.source (withNamed [(citedLine,
      "  <2> USE <1>s\n  <2> QED BY Gap!Upper, Width, Small\n")])))).toOption.map
      (·.scoped.map (·.obligation)) = some (plain.scoped.map (·.obligation)) := by
  rfl

/-! ## Refused, not weakened -/

/-- After the step the name is not in scope: the client refuses tlapm's `TRUE` reading. -/
example : (by_elab (refusedEdits Integer.Leaf.Examples.source
    (withNamed [("<1> QED BY ONLY Gap!Lower", "<1> QED BY ONLY <1>s, Gap!Lower")])) : String) =
    "stepNotInScope <1>s" := rfl
example : (by_elab (refusedEdits Integer.Leaf.Examples.source
    (withNamed [("<1> QED BY ONLY Gap!Lower", "<1> USE <1>s\n<1> QED BY ONLY Gap!Lower")]))
    : String) = "stepNotInScope <1>s" := rfl
example : (by_elab (refusedEdits Integer.Leaf.Examples.source
    (withNamed [("<1> QED BY ONLY Gap!Lower",
      "<1>1. TRUE\n  BY ONLY <1>s\n<1> QED BY ONLY Gap!Lower")]))
    : String) = "stepNotInScope <1>s" := rfl

/-- Nor after the block of a nested named step. -/
example : (by_elab (refusedEdits Integer.Leaf.Examples.source
    (withSuffices [("<1> SUFFICES x + 1 <= y \\/ flag\n" ++ justificationLine ++
        "<1> QED BY ONLY Gap!Lower",
      "<1>1. flag\n  <2>s. SUFFICES x + 1 <= y \\/ flag\n" ++
        "    BY ONLY <2>s, Gap!Upper, Width, Small\n  <2> QED BY ONLY Gap!Lower\n" ++
        "<1> QED BY ONLY <1>1, <2>s")])) : String) = "stepNotInScope <2>s" := rfl

/-- A plain `QED` has no `SUFFICES` assertion in scope. -/
example : refusal .namedSufficient (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [("<1> QED BY ONLY Gap!Lower", "<1> QED BY Gap!Lower")]))) =
    some (.status (.byFacts false [.hypothesis "Lower"] [])) := by
  decide +kernel

/-- `HIDE <1>s`, with or without a `USE` first, is refused under plain `BY`. -/
example : refusal .namedSufficient (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [(citedLine, "  <2> HIDE <1>s\n  <2> QED BY Gap!Upper, Width, Small\n")]))) =
    some .selection := by
  decide +kernel
example : refusal .namedSufficient (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNamed [(citedLine,
      "  <2> USE <1>s\n  <2> HIDE <1>s\n  <2> QED BY Gap!Upper, Width, Small\n")]))) =
    some .selection := by
  decide +kernel

/-- A named `SUFFICES ASSUME NEW … PROVE` is refused, and so is a reused label. (A named
`SUFFICES ASSUME H PROVE F` with one ordinary assumption is resolved, with its own reading of the
label: `NamedSequentSuffices.Examples`.) -/
example : (by_elab (refusedEdits Integer.Leaf.Examples.source
    (withNamed [("<1>s. SUFFICES x + 1 <= y \\/ flag",
      "<1>s. SUFFICES ASSUME NEW z \\in Int, x < y PROVE x + 1 <= y \\/ flag")])) : String) =
    "unsupportedSuffices 4" := rfl
/-- The profile refuses a named step with a single bounded `NEW` and no other assumption too, which
only the exact checker reads (`ProofFrontEnd.prepare`; `ProofFrontEnd/Examples.lean`): the profile's
steps declare no constants. -/
example : (by_elab (refusedEdits Integer.Leaf.Examples.source
    (withNamed [("<1>s. SUFFICES x + 1 <= y \\/ flag",
      "<1>s. SUFFICES ASSUME NEW z \\in Int PROVE x + 1 <= y \\/ flag")])) : String) =
    "unsupportedSuffices 4" := rfl
example : (by_elab (refusedEdits Integer.Leaf.Examples.source
    (withNamed [("<1> QED BY ONLY Gap!Lower",
      "<1>s. x + 1 <= y \\/ flag\n  BY ONLY Gap!Lower\n<1> QED BY ONLY <1>s")])) : String) =
    "duplicateStepLabel <1>s" := rfl

end Silmaril.ProofFormats.TLA.Integer.NamedSuffices.Examples
