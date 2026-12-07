module

public import Silmaril.ProofFormats.TLA.Integer.Suffices.Examples
public meta import Silmaril.ProofFormats.TLA.Integer.Suffices.Examples
import Silmaril.Logic.LinArith.Integer.Thms
import Silmaril.Logic.SAT.LRAT.Thms
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
public meta import Lean

/-! # A plain `BY` justification of an unnamed `SUFFICES F` that uses `F`

The theorem `Gap` of `Integer.Leaf.Examples`, whose goal is `flag`, with this proof in place
of its leaf:

```
<1> SUFFICES x + 1 <= y \/ flag
  BY Gap!Upper, Width, Small
<1> QED BY ONLY Gap!Lower
```

TLA+2 §7.4.4 (tlapm `use_assertion ~suffices:true` in `Proof.Gen`): in the step's proof, its
justification, `F` (`x + 1 <= y \/ flag`) is a usable fact. No citation names it, so `ONLY`
drops it, and plain `BY` keeps it. The justification does not cite `Gap!Lower`, so it needs `F`:
with `Gap!Upper`, `Width` and `Small` alone, `flag` does not follow (`x = y = 0, d = 1`).

`ProofFrontEnd.prepareProofWith` resolves the proof under the integer profile, and the result
is quoted (`resolved`). The kernel then

* converts it with `Profile.toProofWith .sufficient`: the `LeafScope.LeafPolicy` that reads
  plain `BY` only at a leaf whose scope has a `SUFFICES` assertion. The justification becomes
  `Steps.Tree.plain`, and its selection is the shared rule without `ONLY`: the cited facts,
  the declaration domains and `F`, with `Origin.sufficient` (`justification_usable`). The
  front end's usable facts are exactly those;
* certifies the justification from exactly those facts. Its obligation is the one the `QED`
  leaf of `Integer.Steps.Examples` has, with `F` where that leaf has the step `<1>1`
  (`justification_obligation`), and its own certificate is bound to it
  (`justificationCertificate`, `justification_valid`). `QED` is the step leaf of
  `Integer.Steps.Examples` (`continuation_eq`) and reuses its certificate;
* proves the theorem by the `SUFFICES` cut from evidence for both leaves (`evidence`, `gap`).

Controls:

* **`BY ONLY`.** The paired `BY ONLY Gap!Upper, Width, Small` drops `F`. Under the same policy
  it is a `BY ONLY` leaf without `F`, and the certificate is not bound to it
  (`only_unbound`).
* **Defaults.** `Profile.toProof` (`LeafPolicy.byOnly`) still refuses the plain leaf with
  `Error.status`, and on a `BY ONLY` proof both policies give the same tree.
* **Leakage.** `F` is not in `QED`'s scope, and a plain `QED` is refused there. In a nested
  `SUFFICES` inside a step's proof, `F` is usable in its justification only: its own `QED`
  and the enclosing `QED` do not see it, and plain `BY` is refused at both. Inside the
  justification, a nested step's proof sees `F`.
* **Uncited facts.** Plain `BY` adds no uncited hypothesis, assumption or step: `Gap!Lower`,
  `Noise`, the unlabelled hypothesis and `Spare` stay out (`justification_usable`).
* **`USE` and `HIDE`.** A `USE Spare` before the step or inside the justification makes
  `Spare` usable under plain `BY` in the front end; the kernel's selection does not have it,
  so the leaf is refused (`Error.selection`), not weakened. `HIDE Spare` after it restores
  the same leaf.
* **Changed intermediate.** With `x + 2 <= y \/ flag`, the justification's obligation changes
  and the certificate is not bound to it (`changed_unbound`).
* **Missing evidence.** `OMITTED`, missing and bare `OBVIOUS` justifications, and `OMITTED`
  and missing `QED`s, are refused (`Error.status`). Bare `OBVIOUS` would also see `F`, but it
  is not plain `BY`, and no policy reads it.
* **Other forms.** `DEF`, a named `SUFFICES ASSUME … PROVE`, `SUFFICES ASSUME NEW … PROVE`
  and a boxed (temporal) `SUFFICES` are refused by the front end. A named `SUFFICES F` is
  resolved (`NamedSuffices.Examples`), and `LeafPolicy.sufficient` refuses its plain
  justification (`Error.status`).
-/

namespace Silmaril.ProofFormats.TLA.Integer.PlainSuffices.Examples

open Silmaril.Logic.Temporal.TLA
open Smt.Integer Smt.Integer.Leaf DataElab DataElab.Tagged Resolution
open ProofFrontEnd (FactRef ProfiledProof)
open LeafScope (Origin LeafPolicy)
open Silmaril.Logic.Smt.DPLLT (Arith.checkClause Clause)
open Silmaril.Logic.SAT (LRAT.check)
open Integer.Steps.Examples (quoteResolved refusedEdits refusal unbound)
open Integer.Suffices.Examples (withProof withSuffices justificationLine)

universe u

meta section

open Lean

/-- The plain justification of `Gap`. -/
public def plainLine : String := "  BY Gap!Upper, Width, Small\n"

/-- Replace `Gap`'s leaf proof with the `SUFFICES` proof and a plain justification, then apply
`edits`. -/
public def withPlain (edits : List (String × String)) : List (String × String) :=
  withSuffices ((justificationLine, plainLine) :: edits)

/-- The kind of the front end's refusal of `text` with `edits`, in short. -/
public def refusedKind (text : String) (edits : List (String × String)) :
    Elab.Term.TermElabM Expr := do
  let edited ← edits.foldlM (fun text (old, new) => Integer.Examples.edit text old new) text
  match Smt.Integer.Profile.prepareProof edited "Gap" with
  | .error (.frontEnd (.resolution d)) => return toExpr s!"resolution {reprStr d.kind}"
  | .error (.frontEnd (.definitionNotInScope _ name)) => return toExpr s!"definitionNotInScope {name}"
  | .error (.frontEnd (.unsupportedSuffices unit)) => return toExpr s!"unsupportedSuffices {unit}"
  | .error (.unsupportedStep unit) => return toExpr s!"unsupportedStep {unit}"
  | .error e => return toExpr (reprStr e)
  | .ok _ => throwError "expected the shared front end to refuse"

end

set_option maxRecDepth 8192

/-- The plain-`BY` client's refusal of a resolved proof. -/
@[expose] public def refusalWith (r : Profile.ResolvedProof) : Option Profile.Error :=
  match Profile.toProofWith .sufficient r with
  | .ok _ => none
  | .error e => some e

/-! ## The proof as the shared front end resolves it -/

@[expose] public def resolved : Profile.ResolvedProof :=
  by_elab (quoteResolved Integer.Leaf.Examples.source (withPlain []))

/-- The justification is plain `BY` and its usable facts include `F` (`FactRef.sufficient`);
`QED` is `BY ONLY` and they do not. -/
example : (match resolved.proof with
    | .sufficesFormula unit _ (.leaf justStatus justUsable) (.leaf qedStatus qedUsable) =>
      some (justStatus, justUsable.contains (.sufficient unit), qedStatus,
        qedUsable.contains (.sufficient unit))
    | _ => none) = some (
      .byFacts false [.hypothesis "Upper", .assumption 1, .assumption 2], true,
      .byFacts true [.hypothesis "Lower"], false) := by
  decide +kernel

/-- The default client reads `BY ONLY` alone: it refuses the plain justification. -/
example : refusal resolved =
    some (.status (.byFacts false [.hypothesis "Upper", .assumption 1, .assumption 2])) := by
  decide +kernel

/-- The typed proof under `LeafPolicy.sufficient`. -/
@[expose] public def proof : Steps.Proof :=
  (Profile.toProofWith .sufficient resolved).toOption.get (by decide +kernel)

public theorem same_statement : proof.statement = Integer.Leaf.Examples.leaf.statement := by rfl

example : proof.scoped.length = 2 := by decide +kernel

/-- The justification's leaf, with its plain selection. -/
@[expose] public def justificationLeaf : Scoped := proof.scoped[0]'(by decide +kernel)

/-- The leaf of `QED`. -/
@[expose] public def continuationLeaf : Scoped := proof.scoped[1]'(by decide +kernel)

public theorem scoped_eq : proof.scoped = [justificationLeaf, continuationLeaf] := by rfl

example : justificationLeaf.only = false ∧ continuationLeaf.only = true := by decide +kernel

/-- The justification's usable facts: its citations, the three `NEW` domains and `F`. Not
`Gap!Lower`, `Noise`, the unlabelled hypothesis or `Spare`. -/
public theorem justification_usable : justificationLeaf.usable.map (·.origin) =
    [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain, .domain,
      .hypothesis (some "Upper"), .sufficient] := by
  decide +kernel

/-- `F` is the justification's last usable fact, and `QED`'s goal. -/
example : justificationLeaf.usable.getLast?.map (·.term) = some continuationLeaf.statement.goal := by
  rfl

/-- The justification's obligation is that of the `QED` leaf of `Integer.Steps.Examples`,
which uses the step `<1>1`, with the same formula, where this leaf uses `F`. -/
public theorem justification_obligation :
    justificationLeaf.obligation = Integer.Steps.Examples.qedLeaf.obligation := by
  rfl

/-- `QED` proves `F` with `BY ONLY Gap!Lower`, in the scope before the step: it is the step leaf
of `Integer.Steps.Examples`, and `F` is not among its facts. -/
public theorem continuation_eq : continuationLeaf = Integer.Steps.Examples.stepLeaf.toScoped := by
  rfl

example : continuationLeaf.statement.facts.any (·.origin == .sufficient) = false := by
  decide +kernel

/-! ## Certificates, bound to each leaf's obligation -/

@[expose] public def justificationAdmitted : Admitted :=
  justificationLeaf.admit.toOption.get (by decide +kernel)

public theorem justification_admit : justificationLeaf.admit = .ok justificationAdmitted :=
  Integer.Steps.Examples.ok_get _

/-- The justification types `d`, `x`, `y` and `flag`; `F` is encoded where `<1>1` is. -/
public theorem justification_cnf :
    justificationAdmitted.encoding.cnf = Integer.Leaf.Examples.directCnf := by
  decide +kernel

/-- `¬(x + 1 ≤ y) ∨ ¬(y < x + d) ∨ ¬(d ≤ 1)`. -/
@[expose] public def integral : Clause justificationAdmitted.encoding.atoms :=
  [⟨⟨3, by decide +kernel⟩, false⟩, ⟨⟨1, by decide +kernel⟩, false⟩,
    ⟨⟨0, by decide +kernel⟩, false⟩]

@[expose] public def justificationCertificate : Scoped.Certificate justificationLeaf :=
  .ofAdmit justification_admit [integral]

public theorem integral_checks :
    Arith.checkClause leafKey _ integral Integer.Steps.Examples.integralWeights = true := by
  decide +kernel

/-- `¬flag` and `Gap!Upper` give `y < x + d`; `F` gives `x + 1 ≤ y`; `d ≤ 1` is unit; the
lemma is then falsified. -/
public theorem justification_refutation_checks :
    LRAT.check justificationCertificate.input.cnf Integer.Steps.Examples.qedRefutation = true := by
  decide +kernel

/-- Evidence for each leaf, bound to its own obligation: the justification's certificate, and
the step certificate of `Integer.Steps.Examples` for `QED`. -/
@[expose] public noncomputable def evidence : ∀ leaf ∈ proof.scoped, Steps.ScopedEvidence leaf := by
  intro leaf member
  rw [scoped_eq] at member
  by_cases h : leaf = justificationLeaf
  · subst h
    exact ⟨justificationCertificate,
      fun _ hC => ⟨Integer.Steps.Examples.integralWeights, (List.mem_singleton.mp hC) ▸ integral_checks⟩,
      Integer.Steps.Examples.qedRefutation, justification_refutation_checks⟩
  · have : leaf = continuationLeaf := by
      rcases List.mem_cons.mp member with rfl | member
      · exact absurd rfl h
      · exact List.mem_singleton.mp member
    subst this
    rw [continuation_eq]
    exact ⟨Integer.Steps.Examples.stepCertificate.toScoped,
      fun _ hC => ⟨Integer.Steps.Examples.successorWeights,
        (List.mem_singleton.mp hC) ▸ Integer.Steps.Examples.successor_checks⟩,
      Integer.Steps.Examples.stepRefutation, Integer.Steps.Examples.step_refutation_checks⟩

/-- The justification: its usable facts, `F` among them, entail `flag`. -/
public theorem justification_valid (policy : Policy.{u}) : justificationLeaf.Valid policy :=
  justificationCertificate.valid_of_lrat
    (fun _ hC => ⟨Integer.Steps.Examples.integralWeights, (List.mem_singleton.mp hC) ▸ integral_checks⟩)
    Integer.Steps.Examples.qedRefutation justification_refutation_checks policy

/-- The parsed theorem, by the `SUFFICES` cut from evidence for both leaves. -/
public theorem gap (policy : Policy.{u}) : proof.Valid policy :=
  Steps.Proof.valid_of_scopedEvidence evidence policy

/-! ## Controls: `BY ONLY` drops `F`, and the defaults are unchanged -/

/-- The paired `BY ONLY` justification, under the same policy. -/
@[expose] public def paired : Steps.Proof :=
  (Profile.toProofWith .sufficient (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSuffices [(justificationLine, "  BY ONLY Gap!Upper, Width, Small\n")])))).toOption.get
    (by decide +kernel)

example : (paired.scoped[0]?).map (fun leaf => (leaf.only, leaf.usable.map (·.origin))) =
    some (true, [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain,
      .domain, .hypothesis (some "Upper")]) := by decide +kernel

/-- The certificate that uses `F` is not bound to the `BY ONLY` justification. That leaf is
invalid: `x = y = 0, d = 1, flag = FALSE`. -/
public theorem only_unbound :
    (paired.scoped[0]?).map (·.obligation) ≠
      some (.ok justificationCertificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

/-- On a `BY ONLY` proof the policy reads what the default reads. -/
example : (paired.scoped[0]?).map (·.obligation) =
    (Integer.Suffices.Examples.uncited.leaves[0]?).map (·.obligation) := by rfl
example : (Profile.toProofWith .sufficient Integer.Suffices.Examples.resolved).toOption.map
      (·.scoped.map (·.obligation)) =
    some (Integer.Suffices.Examples.proof.leaves.map (·.obligation)) := by rfl

/-! ## Controls: `F` does not leak -/

/-- A plain `QED` is outside every `SUFFICES` justification: refused. -/
example : refusalWith (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withPlain [("<1> QED BY ONLY Gap!Lower", "<1> QED BY Gap!Lower")]))) =
    some (.status (.byFacts false [.hypothesis "Lower"])) := by
  decide +kernel

/-- A `SUFFICES` in a step's proof, with a plain justification `BY Width` that needs its `F`
(`x < y \/ flag`): `F` is a fact of that justification only. -/
@[expose] public def nested : Steps.Proof :=
  (Profile.toProofWith .sufficient (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withProof ("<1>1. x + 1 <= y \\/ flag\n  <2> SUFFICES x < y \\/ flag\n    BY Width\n" ++
      "  <2> QED BY ONLY Gap!Lower\n<1> QED BY ONLY <1>1, Gap!Upper, Width, Small") [])))).toOption.get
    (by decide +kernel)

example : nested.scoped.map (fun leaf => (leaf.only, leaf.usable.map (·.origin))) =
    [(false, [.assumption (some "Width"), .domain, .domain, .domain, .sufficient]),
      (true, [.domain, .domain, .domain, .hypothesis (some "Lower")]),
      (true, [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain, .domain,
        .hypothesis (some "Upper"), .step 1 "1"])] := by
  decide +kernel

/-- Plain `BY` at the nested `QED` or at the enclosing `QED` is refused: `F` is not there. -/
example : refusalWith (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withProof ("<1>1. x + 1 <= y \\/ flag\n  <2> SUFFICES x < y \\/ flag\n    BY Width\n" ++
      "  <2> QED BY Gap!Lower\n<1> QED BY ONLY <1>1, Gap!Upper, Width, Small") []))) =
    some (.status (.byFacts false [.hypothesis "Lower"])) := by
  decide +kernel
example : refusalWith (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withProof ("<1>1. x + 1 <= y \\/ flag\n  <2> SUFFICES x < y \\/ flag\n    BY Width\n" ++
      "  <2> QED BY ONLY Gap!Lower\n<1> QED BY <1>1, Gap!Upper, Width, Small") []))) =
    some (.status (.byFacts false [.step ⟨1, "1"⟩, .hypothesis "Upper", .assumption 1,
      .assumption 2])) := by
  decide +kernel

/-- Inside the justification, a nested step's proof is in `F`'s scope, and so is the nested
`QED`; `F` is still not a fact of the outer `QED`. -/
@[expose] public def inner : Steps.Proof :=
  (Profile.toProofWith .sufficient (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSuffices [(justificationLine,
      "  <2>1. flag\n    BY Gap!Upper, Width, Small\n  <2> QED BY <2>1\n")])))).toOption.get
    (by decide +kernel)

example : inner.scoped.map (fun leaf => (leaf.only, leaf.usable.map (·.origin))) =
    [(false, [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain, .domain,
        .hypothesis (some "Upper"), .sufficient]),
      (false, [.domain, .domain, .domain, .sufficient, .step 2 "1"]),
      (true, [.domain, .domain, .domain, .hypothesis (some "Lower")])] := by
  decide +kernel

/-! ## Controls: `USE` and `HIDE` -/

/-- `USE Spare` before the step: the front end's plain selection has `Spare`, the kernel's
does not. Refused, not weakened. -/
example : refusalWith (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withPlain [("<1> SUFFICES", "<1> USE Spare\n<1> SUFFICES")]))) = some .selection := by
  decide +kernel

/-- So is a `USE` inside the justification. -/
example : refusalWith (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSuffices [(justificationLine,
      "  <2> USE Spare\n  <2> QED BY Gap!Upper, Width, Small\n")]))) = some .selection := by
  decide +kernel

/-- `HIDE Spare` after it gives back the same leaf. -/
@[expose] public def hidden : Steps.Proof :=
  (Profile.toProofWith .sufficient (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withPlain [("<1> SUFFICES", "<1> USE Spare\n<1> HIDE Spare\n<1> SUFFICES")])))).toOption.get
    (by decide +kernel)

example : (hidden.scoped[0]?).map (·.obligation) = some justificationLeaf.obligation := by rfl

/-- Under `BY ONLY`, the `USE`d fact is dropped, and the leaf is read. -/
example : refusalWith (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSuffices [("<1> SUFFICES", "<1> USE Spare\n<1> SUFFICES")]))) = none := by
  decide +kernel

/-! ## Controls: a changed intermediate, missing evidence and other forms -/

/-- `x + 2 <= y \/ flag` for `F`: the justification's obligation changes, and the certificate
is not bound to it. -/
@[expose] public def changed : Steps.Proof :=
  (Profile.toProofWith .sufficient (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withPlain [("SUFFICES x + 1 <= y", "SUFFICES x + 2 <= y")])))).toOption.get
    (by decide +kernel)

public theorem changed_unbound :
    (changed.scoped[0]?).map (·.obligation) ≠
      some (.ok justificationCertificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

/-- `OMITTED`, missing and bare `OBVIOUS` justifications are refused, although `OBVIOUS` would
see `F` as well. -/
example : refusalWith (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSuffices [(justificationLine, "  OMITTED\n")]))) = some (.status .omitted) := by
  decide +kernel
example : refusalWith (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSuffices [(justificationLine, "")]))) = some (.status .missing) := by
  decide +kernel
example : refusalWith (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSuffices [(justificationLine, "  OBVIOUS\n")]))) = some (.status .obvious) := by
  decide +kernel

/-- So are an `OMITTED` and a missing `QED`: `F` must be proved. -/
example : refusalWith (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withPlain [("QED BY ONLY Gap!Lower", "QED OMITTED")]))) = some (.status .omitted) := by
  decide +kernel
example : refusalWith (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withPlain [("<1> QED BY ONLY Gap!Lower", "<1> QED")]))) = some (.status .missing) := by
  decide +kernel

/-- `DEF`, a named `SUFFICES ASSUME NEW … PROVE`, `SUFFICES ASSUME NEW … PROVE` and a boxed
`SUFFICES` are refused by the front end. (A named `SUFFICES ASSUME H PROVE F` with one ordinary
assumption is resolved: `NamedSequentSuffices.Examples`.) -/
example : (by_elab (refusedKind Integer.Leaf.Examples.source
    (withPlain [(plainLine, "  BY Gap!Upper, Width, Small DEF Width\n")])) : String) =
    "definitionNotInScope Width" := rfl
example : (by_elab (refusedKind Integer.Leaf.Examples.source
    (withPlain [("<1> SUFFICES x + 1 <= y \\/ flag",
      "<1>1. SUFFICES ASSUME NEW z \\in Int, x < y PROVE x + 1 <= y \\/ flag")])) : String) =
    "unsupportedSuffices 4" := rfl

/-- A named `SUFFICES F` is resolved (`NamedSuffices.Examples`), but `LeafPolicy.sufficient`
does not read its plain justification: its `F` is an `Origin.namedSufficient` fact, which the
policy does not name. -/
example : refusalWith (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withPlain [("<1> SUFFICES", "<1>1. SUFFICES")]))) =
    some (.status (.byFacts false [.hypothesis "Upper", .assumption 1, .assumption 2] [])) := by
  decide +kernel
example : (by_elab (refusedKind Integer.Leaf.Examples.source
    (withPlain [("SUFFICES x + 1 <= y \\/ flag", "SUFFICES ASSUME NEW z \\in Int PROVE x + 1 <= y")]))
    : String) = "unsupportedStep 4" := rfl
/-- An unnamed step with several bounded `NEW`s, which only the exact checker reads
(`ProofFrontEnd.prepare`; `ProofFrontEnd/Examples.lean`), is refused as the one-`NEW` step is: the
profile's steps declare no constants. -/
example : (by_elab (refusedKind Integer.Leaf.Examples.source
    (withPlain [("SUFFICES x + 1 <= y \\/ flag",
      "SUFFICES ASSUME NEW z \\in Int, NEW w \\in Int PROVE x + 1 <= y")]))
    : String) = "unsupportedStep 4" := rfl
example : (by_elab (refusedKind Integer.Leaf.Examples.source
    (withPlain [("SUFFICES x + 1 <= y \\/ flag", "SUFFICES [](x + 1 <= y \\/ flag)")]))
    : String) = "resolution Silmaril.Logic.Temporal.TLA.Resolution.DiagnosticKind.unsupported\n  (Silmaril.Logic.Temporal.TLA.Resolution.Unsupported.actionOrTemporal)" := rfl

end Silmaril.ProofFormats.TLA.Integer.PlainSuffices.Examples
