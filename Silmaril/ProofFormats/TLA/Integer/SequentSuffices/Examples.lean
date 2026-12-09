module

public import Silmaril.ProofFormats.TLA.Integer.PlainSuffices.Examples
public meta import Silmaril.ProofFormats.TLA.Integer.PlainSuffices.Examples
import Silmaril.Logic.LinArith.Integer.Thms
import Silmaril.Logic.SAT.LRAT.Thms
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
public meta import Lean

/-! # An unnamed `SUFFICES ASSUME H PROVE F` that uses both the conditional and `H`

The theorem `Gap` of `Integer.Leaf.Examples`, whose goal is `flag`, with this proof in place
of its leaf:

```
<1> SUFFICES ASSUME x < y PROVE flag
  BY Gap!Lower
<1> QED BY Gap!Upper, Width, Small
```

TLA+2 §7.4.4 and tlapm (`Proof.Gen`: `use_assertion ~suffices:true` for the step's proof,
`prove_assertion ~suffices:true` for the rest of the block):

* in the step's proof, the whole conditional judgment `ASSUME x < y PROVE flag` is a usable
  fact, and `x < y` is not;
* in the rest of the block, the goal is `flag` and `x < y` is a usable fact (visible, because
  the step is unnamed);
* no citation names either, so `ONLY` drops both, and neither reaches an enclosing block.

tlapm's SMT back end prints a sequent fact with one visible hypothesis as `(=> H F)`. The
kernel builds that formula itself from `H` and `F` (`Steps.conditional`), and only where `H` is
a Boolean of the typed fragment over the context before the step (`Steps.decides`). The cut
(`Steps.Statement.valid_of_sufficesSequent`) then proves `H => F` in every valuation of the
context from the continuation's judgment, so the conditional is never assumed.

Both leaves need what plain `BY` adds:

* the justification needs the conditional: from `Gap!Lower` (`x < y \/ flag`) alone, `flag`
  does not follow (`x = 0, y = 1`); with `x < y => flag` it does, by cases;
* `QED` needs `H`: from `Gap!Upper`, `Width` and `Small` alone, `flag` does not follow
  (`x = y = 0, d = 1`); with `x < y`, `y < x + d <= x + 1` is impossible over the integers.

`ProofFrontEnd.prepareProofWith` resolves the proof under the integer profile
(`ProfiledProof.sufficesSequent`, with `H` and `F` lowered separately), and the result is
quoted (`resolved`). The kernel converts it with `Profile.toProofWith .sequent`, certifies
each leaf from exactly its usable facts with its own certificate, and proves the theorem by
the cut (`evidence`, `gap`).

Controls:

* **Policies.** The default refuses the plain justification, and `LeafPolicy.sufficient`
  reads the justification but refuses the plain `QED`, whose usable context is `H`.
* **`BY ONLY`.** It drops the conditional from the justification and `H` from `QED`; the
  certificates are not bound to either (`only_justification_unbound`, `only_qed_unbound`).
* **Wrong premise.** A justification citing `Gap!Upper` instead of `Gap!Lower` changes the
  obligation (`wrong_unbound`).
* **Swapped and changed goals.** `SUFFICES ASSUME flag PROVE x < y` changes both leaves
  (`swapped_justification_unbound`, `swapped_qed_unbound`); `ASSUME x <= y` changes both too
  (`changed_justification_unbound`, `changed_qed_unbound`).
* **Missing proofs.** `OMITTED`, missing and bare `OBVIOUS` justifications and `QED`s are
  refused (`Error.status`).
* **Leakage.** `H` is not a fact of the justification or of a step inside it, and the
  conditional is not a fact of `QED`. In a `SUFFICES ASSUME` inside a step's proof, `H` is a
  fact of its own `QED` only: the enclosing `QED` does not see it, and plain `BY` is refused
  there.
* **Binding.** A `NEW` assumption gives `unsupportedSuffices`, a labelled
  assumption `unsupportedLabel`, `DEF` `definitionNotInScope`, a boxed assumption
  `actionOrTemporal`, and a `USE`d fact under plain `BY` `Error.selection`. An assumption
  outside the typed fragment (`x * y < 3`) is refused (`Error.premise`), since `H => F` is not
  then the reading of the judgment. A named step is resolved (`NamedSequentSuffices.Examples`),
  but `LeafPolicy.sequent` reads neither of its plain leaves. Two ordinary assumptions are read,
  each its own fact with its own key (`SequentComponents.Examples`).
-/

namespace Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples

open Silmaril.Logic.Temporal.TLA
open Smt.Integer Smt.Integer.Leaf DataElab DataElab.Tagged Resolution
open ProofFrontEnd (FactRef ProfiledProof)
open LeafScope (Origin LeafPolicy)
open Silmaril.Logic.Smt.DPLLT (Arith.checkClause Clause)
open Silmaril.Logic.SAT (LRAT.check)
open Integer.Steps.Examples (quoteResolved refusal unbound)
open Integer.Suffices.Examples (withProof)

universe u

meta section

open Lean

/-- The proof of `Gap` with an unnamed `SUFFICES ASSUME H PROVE F`. -/
public def sequentProof : String :=
  "<1> SUFFICES ASSUME x < y PROVE flag\n  BY Gap!Lower\n<1> QED BY Gap!Upper, Width, Small"

/-- Replace `Gap`'s leaf proof with `sequentProof`, then apply `edits`. -/
public def withSequent (edits : List (String × String)) : List (String × String) :=
  withProof sequentProof edits

end

set_option maxRecDepth 8192

/-- The client's refusal of a resolved proof under a policy. -/
@[expose] public def refusalWith (policy : LeafPolicy) (r : Profile.ResolvedProof) :
    Option Profile.Error :=
  match Profile.toProofWith policy r with
  | .ok _ => none
  | .error e => some e

/-! ## The proof as the shared front end resolves it -/

@[expose] public def resolved : Profile.ResolvedProof :=
  by_elab (quoteResolved Integer.Leaf.Examples.source (withSequent []))

/-- The justification sees the sequent (`FactRef.sufficient`) and not `H`; `QED` sees `H`
(`FactRef.assumed`) and not the sequent. Both are plain `BY`. -/
example : (match resolved.proof with
    | .sufficesSequent unit _ _ (.leaf justStatus justUsable) (.leaf qedStatus qedUsable) =>
      some (justStatus, justUsable.contains (.sufficient unit), justUsable.contains (.assumed unit),
        qedStatus, qedUsable.contains (.sufficient unit), qedUsable.contains (.assumed unit))
    | _ => none) = some (
      .byFacts false [.hypothesis "Lower"], true, false,
      .byFacts false [.hypothesis "Upper", .assumption 1, .assumption 2], false, true) := by
  decide +kernel

/-- The default reads `BY ONLY` alone, and `LeafPolicy.sufficient` reads plain `BY` only where
a `SUFFICES` assertion is usable: neither reads `QED`, whose usable context is `H`. -/
example : refusal resolved = some (.status (.byFacts false [.hypothesis "Lower"])) := by
  decide +kernel
example : refusalWith .sufficient resolved =
    some (.status (.byFacts false [.hypothesis "Upper", .assumption 1, .assumption 2])) := by
  decide +kernel

/-- The typed proof under `LeafPolicy.sequent`. -/
@[expose] public def proof : Steps.Proof :=
  (Profile.toProofWith .sequent resolved).toOption.get (by decide +kernel)

public theorem same_statement : proof.statement = Integer.Leaf.Examples.leaf.statement := by rfl

/-- The step's assumption and conclusion, lowered separately by the front end. -/
@[expose] public def premise : Term :=
  match proof.tree with
  | .sufficesSequent premise _ _ _ => premise
  | _ => .boolean false

@[expose] public def conclusion : Term :=
  match proof.tree with
  | .sufficesSequent _ conclusion _ _ => conclusion
  | _ => .boolean false

/-- `H` is decided over the context before the step, so the conditional is a fact of the
justification. -/
public theorem decided : Steps.decides proof.statement premise = true := by decide +kernel

example : proof.scoped.length = 2 := by decide +kernel

@[expose] public def justificationLeaf : Scoped := proof.scoped[0]'(by decide +kernel)
@[expose] public def continuationLeaf : Scoped := proof.scoped[1]'(by decide +kernel)

public theorem scoped_eq : proof.scoped = [justificationLeaf, continuationLeaf] := by rfl

example : justificationLeaf.only = false ∧ continuationLeaf.only = false := by decide +kernel

/-- The justification's usable facts: the three `NEW` domains, `Gap!Lower` and the
conditional. Not `H`, `Gap!Upper`, `Noise`, the unlabelled hypothesis or any assumption. -/
public theorem justification_usable : justificationLeaf.usable.map (·.origin) =
    [.domain, .domain, .domain, .hypothesis (some "Lower"), .sufficient] := by
  decide +kernel

/-- The conditional is `H => F`, built by the kernel from the step's `H` and `F`. -/
public theorem justification_conditional :
    justificationLeaf.usable.getLast?.map (·.term) =
      some (Steps.conditional premise conclusion) := by
  rfl

/-- The justification proves the theorem's goal. -/
example : justificationLeaf.statement.goal = proof.statement.goal := by rfl

/-- `QED`'s usable facts: its citations, the domains and `H`. Not the conditional. -/
public theorem continuation_usable : continuationLeaf.usable.map (·.origin) =
    [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain, .domain,
      .hypothesis (some "Upper"), .assumed] := by
  decide +kernel

/-- `QED` proves `F` from `H`. -/
public theorem continuation_opens :
    continuationLeaf.usable.getLast?.map (·.term) = some premise ∧
      continuationLeaf.statement.goal = conclusion := ⟨rfl, rfl⟩

/-! ## Certificates, bound to each leaf's obligation -/

@[expose] public def justificationAdmitted : Admitted :=
  justificationLeaf.admit.toOption.get (by decide +kernel)
@[expose] public def continuationAdmitted : Admitted :=
  continuationLeaf.admit.toOption.get (by decide +kernel)

public theorem justification_admit : justificationLeaf.admit = .ok justificationAdmitted :=
  Integer.Steps.Examples.ok_get _
public theorem continuation_admit : continuationLeaf.admit = .ok continuationAdmitted :=
  Integer.Steps.Examples.ok_get _

/-- Variables `1` and `2` are `x < y` and `flag`; `3` and `4` name `Gap!Lower` and the
conditional; the last clause is the negated goal. -/
public theorem justification_cnf : justificationAdmitted.encoding.cnf =
    [[-3, 1, 2], [3, -1], [3, -2], [3], [-4, -1, 2], [4, 1], [4, -2], [4], [-2]] := by
  decide +kernel

/-- Variables `1`–`4` are `d ≤ 1`, `y < x + d`, `flag` and `x < y` (`H`); `5` names
`Gap!Upper`; the last clause is the negated goal. -/
public theorem continuation_cnf : continuationAdmitted.encoding.cnf =
    [[1], [-5, 2, 3], [5, -2], [5, -3], [5], [4], [-3]] := by
  decide +kernel

@[expose] public def justificationCertificate : Scoped.Certificate justificationLeaf :=
  .ofAdmit justification_admit []

/-- `¬(x < y) ∨ ¬(y < x + d) ∨ ¬(d ≤ 1)`. -/
@[expose] public def integral : Clause continuationAdmitted.encoding.atoms :=
  [⟨⟨3, by decide +kernel⟩, false⟩, ⟨⟨1, by decide +kernel⟩, false⟩,
    ⟨⟨0, by decide +kernel⟩, false⟩]

@[expose] public def continuationCertificate : Scoped.Certificate continuationLeaf :=
  .ofAdmit continuation_admit [integral]

public theorem integral_checks :
    Arith.checkClause leafKey _ integral Integer.Steps.Examples.integralWeights = true := by
  decide +kernel

/-- `¬flag` (9) and `Gap!Lower` (4, 1) give `x < y`; the conditional (8, 5) is then falsified.
No integer lemma is needed. -/
@[expose] public def justificationRefutation : List Silmaril.Logic.SAT.LRAT.Step := [.add 10 [] [9, 4, 1, 8, 5]]

/-- `¬flag` (7) and `Gap!Upper` (5, 2) give `y < x + d`; `H` (6) and `d ≤ 1` (1) are units; the
lemma (8) is then falsified. -/
@[expose] public def continuationRefutation : List Silmaril.Logic.SAT.LRAT.Step := [.add 9 [] [7, 5, 2, 6, 1, 8]]

public theorem justification_refutation_checks :
    LRAT.check justificationCertificate.input.cnf justificationRefutation = true := by
  decide +kernel

public theorem continuation_refutation_checks :
    LRAT.check continuationCertificate.input.cnf continuationRefutation = true := by
  decide +kernel

/-- The justification: the domains, `Gap!Lower` and the conditional entail `flag`. -/
public theorem justification_valid (policy : Policy.{u}) : justificationLeaf.Valid policy :=
  justificationCertificate.valid_of_lrat (fun _ hC => nomatch hC)
    justificationRefutation justification_refutation_checks policy

/-- `QED`: its citations, the domains and `H` entail `F`. -/
public theorem continuation_valid (policy : Policy.{u}) : continuationLeaf.Valid policy :=
  continuationCertificate.valid_of_lrat
    (fun _ hC => ⟨Integer.Steps.Examples.integralWeights, (List.mem_singleton.mp hC) ▸ integral_checks⟩)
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
      fun _ hC => ⟨Integer.Steps.Examples.integralWeights, (List.mem_singleton.mp hC) ▸ integral_checks⟩,
      continuationRefutation, continuation_refutation_checks⟩

/-- The parsed theorem, by the `SUFFICES ASSUME` cut from evidence for both leaves. -/
public theorem gap (policy : Policy.{u}) : proof.Valid policy :=
  Steps.Proof.valid_of_scopedEvidence evidence policy

/-- The same, from the two leaf judgments and the cut alone. -/
example (policy : Policy.{u}) : proof.statement.obligation.Valid policy :=
  Steps.Statement.valid_of_sufficesSequent
    (Scoped.valid_statement (justification_valid policy))
    (Scoped.valid_statement (continuation_valid policy))

/-! ## Controls: `BY ONLY` drops the conditional and `H` -/

/-- `BY ONLY Gap!Lower` in the justification: the conditional is dropped. The leaf is invalid
(`x = 0, y = 1, flag = FALSE`), and the certificate is not bound to it. -/
@[expose] public def onlyJustification : Steps.Proof :=
  (Profile.toProofWith .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSequent [("  BY Gap!Lower\n", "  BY ONLY Gap!Lower\n")])))).toOption.get
    (by decide +kernel)

example : (onlyJustification.scoped[0]?).map (fun leaf => (leaf.only, leaf.usable.map (·.origin))) =
    some (true, [.domain, .domain, .domain, .hypothesis (some "Lower")]) := by decide +kernel

public theorem only_justification_unbound :
    (onlyJustification.scoped[0]?).map (·.obligation) ≠
      some (.ok justificationCertificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

/-- `QED BY ONLY Gap!Upper, Width, Small`: `H` is dropped. The leaf is invalid
(`x = y = 0, d = 1, flag = FALSE`), and the certificate is not bound to it. -/
@[expose] public def onlyQed : Steps.Proof :=
  (Profile.toProofWith .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSequent [("QED BY Gap!Upper", "QED BY ONLY Gap!Upper")])))).toOption.get
    (by decide +kernel)

example : (onlyQed.scoped[1]?).map (fun leaf => (leaf.only, leaf.usable.map (·.origin))) =
    some (true, [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain,
      .domain, .hypothesis (some "Upper")]) := by decide +kernel

public theorem only_qed_unbound :
    (onlyQed.scoped[1]?).map (·.obligation) ≠
      some (.ok continuationCertificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

/-- Both `BY ONLY` is read by the default as well, with the same obligations. -/
example : (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSequent [("  BY Gap!Lower\n", "  BY ONLY Gap!Lower\n"),
      ("QED BY Gap!Upper", "QED BY ONLY Gap!Upper")])))).toOption.map
      (·.scoped.map (·.obligation)) =
    some ((onlyJustification.scoped.take 1 ++ onlyQed.scoped.drop 1).map (·.obligation)) := by
  rfl

/-! ## Controls: a wrong premise and swapped or changed goals -/

/-- The encoded CNF of an obligation, which tells apart obligations with the same atoms. -/
@[expose] public def cnfOf : Except Leaf.Error Obligation → Option Silmaril.Logic.SAT.CNF
  | .ok o => (Smt.Integer.admit o).toOption.map (·.encoding.cnf)
  | .error _ => none

/-- A leaf whose obligation encodes to another CNF is not the certificate's obligation. -/
public theorem unboundCnf {r : Option (Except Leaf.Error Obligation)} {o : Obligation}
    (differs : r.map cnfOf ≠ some (cnfOf (.ok o))) : r ≠ some (.ok o) := by
  rintro rfl
  exact differs rfl

/-- The justification cites `Gap!Upper` instead of `Gap!Lower`. -/
@[expose] public def wrong : Steps.Proof :=
  (Profile.toProofWith .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSequent [("  BY Gap!Lower\n", "  BY Gap!Upper\n")])))).toOption.get
    (by decide +kernel)

public theorem wrong_unbound :
    (wrong.scoped[0]?).map (·.obligation) ≠
      some (.ok justificationCertificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

/-- `SUFFICES ASSUME flag PROVE x < y`: `H` and `F` swapped. -/
@[expose] public def swapped : Steps.Proof :=
  (Profile.toProofWith .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSequent [("ASSUME x < y PROVE flag", "ASSUME flag PROVE x < y")])))).toOption.get
    (by decide +kernel)

public theorem swapped_justification_unbound :
    (swapped.scoped[0]?).map (·.obligation) ≠
      some (.ok justificationCertificate.input.admitted.obligation) :=
  unboundCnf (by decide +kernel)

public theorem swapped_qed_unbound :
    (swapped.scoped[1]?).map (·.obligation) ≠
      some (.ok continuationCertificate.input.admitted.obligation) :=
  unboundCnf (by decide +kernel)

/-- `SUFFICES ASSUME x <= y PROVE flag`: a changed assumption. -/
@[expose] public def changed : Steps.Proof :=
  (Profile.toProofWith .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSequent [("ASSUME x < y", "ASSUME x <= y")])))).toOption.get
    (by decide +kernel)

public theorem changed_justification_unbound :
    (changed.scoped[0]?).map (·.obligation) ≠
      some (.ok justificationCertificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

public theorem changed_qed_unbound :
    (changed.scoped[1]?).map (·.obligation) ≠
      some (.ok continuationCertificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

/-! ## Controls: missing proofs -/

example : refusalWith .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSequent [("  BY Gap!Lower\n", "  OMITTED\n")]))) = some (.status .omitted) := by
  decide +kernel
example : refusalWith .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSequent [("  BY Gap!Lower\n", "")]))) = some (.status .missing) := by
  decide +kernel
example : refusalWith .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSequent [("  BY Gap!Lower\n", "  OBVIOUS\n")]))) = some (.status .obvious) := by
  decide +kernel
example : refusalWith .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSequent [("QED BY Gap!Upper, Width, Small", "QED OMITTED")]))) =
    some (.status .omitted) := by
  decide +kernel
example : refusalWith .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSequent [("<1> QED BY Gap!Upper, Width, Small", "<1> QED")]))) =
    some (.status .missing) := by
  decide +kernel
example : refusalWith .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSequent [("QED BY Gap!Upper, Width, Small", "QED OBVIOUS")]))) =
    some (.status .obvious) := by
  decide +kernel

/-! ## Controls: `H` and the conditional do not leak -/

/-- A step inside the justification sees the conditional, not `H`. -/
@[expose] public def inner : Steps.Proof :=
  (Profile.toProofWith .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSequent [("  BY Gap!Lower\n",
      "  <2>1. flag\n    BY Gap!Lower\n  <2> QED BY <2>1\n")])))).toOption.get
    (by decide +kernel)

example : inner.scoped.map (fun leaf => (leaf.only, leaf.usable.map (·.origin))) =
    [(false, [.domain, .domain, .domain, .hypothesis (some "Lower"), .sufficient]),
      (false, [.domain, .domain, .domain, .sufficient, .step 2 "1"]),
      (false, [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain,
        .domain, .hypothesis (some "Upper"), .assumed])] := by
  decide +kernel

/-- A `SUFFICES ASSUME` in a step's proof: `H` is a fact of its own `QED` only. -/
@[expose] public def nested : Steps.Proof :=
  (Profile.toProofWith .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withProof ("<1>1. flag\n  <2> SUFFICES ASSUME x < y PROVE flag\n    BY Gap!Lower\n" ++
      "  <2> QED BY Gap!Upper, Width, Small\n<1> QED BY ONLY <1>1") [])))).toOption.get
    (by decide +kernel)

example : nested.scoped.map (fun leaf => (leaf.only, leaf.usable.map (·.origin))) =
    [(false, [.domain, .domain, .domain, .hypothesis (some "Lower"), .sufficient]),
      (false, [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain,
        .domain, .hypothesis (some "Upper"), .assumed]),
      (true, [.domain, .domain, .domain, .step 1 "1"])] := by
  decide +kernel

/-- The nested leaves are those of `proof`, so the same certificates prove them. -/
example : (nested.scoped.take 2).map (·.obligation) = proof.scoped.map (·.obligation) := by
  rfl

/-- Plain `BY` at the enclosing `QED` is refused: neither `H` nor the conditional is there. -/
example : refusalWith .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withProof ("<1>1. flag\n  <2> SUFFICES ASSUME x < y PROVE flag\n    BY Gap!Lower\n" ++
      "  <2> QED BY Gap!Upper, Width, Small\n<1> QED BY <1>1") []))) =
    some (.status (.byFacts false [.step ⟨1, "1"⟩])) := by
  decide +kernel

/-! ## Controls: binding -/

/-- A `USE`d fact is usable under plain `BY` in the front end and not in the kernel's
selection: refused, not weakened. -/
example : refusalWith .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSequent [("<1> QED", "<1> USE Spare\n<1> QED")]))) = some .selection := by
  decide +kernel

/-- An assumption outside the typed fragment is not decided: refused. -/
example : refusalWith .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSequent [("ASSUME x < y", "ASSUME x * y < 3")]))) = some .premise := by
  decide +kernel

/-- A `NEW` assumption, a label, `DEF` and a boxed assumption are refused by the front end. (Two
ordinary assumptions are read: `SequentComponents.Examples`.) -/
example : (by_elab (Integer.PlainSuffices.Examples.refusedKind Integer.Leaf.Examples.source
    (withSequent [("ASSUME x < y", "ASSUME NEW z \\in Int, x < y")])) : String) =
    "unsupportedSuffices 4" := rfl
example : (by_elab (Integer.PlainSuffices.Examples.refusedKind Integer.Leaf.Examples.source
    (withSequent [("ASSUME x < y", "ASSUME A :: x < y")])) : String) =
    "Silmaril.Logic.Temporal.TLA.ProofFrontEnd.ProfileDiagnostic.frontEnd\n  (Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Diagnostic.unsupportedLabel 4 \"A\")" := rfl
example : (by_elab (Integer.PlainSuffices.Examples.refusedKind Integer.Leaf.Examples.source
    (withSequent [("  BY Gap!Lower\n", "  BY Gap!Lower DEF Width\n")])) : String) =
    "definitionNotInScope Width" := rfl
example : (by_elab (Integer.PlainSuffices.Examples.refusedKind Integer.Leaf.Examples.source
    (withSequent [("ASSUME x < y", "ASSUME [](x < y)")])) : String) =
    "resolution Silmaril.Logic.Temporal.TLA.Resolution.DiagnosticKind.unsupported\n  (Silmaril.Logic.Temporal.TLA.Resolution.Unsupported.actionOrTemporal)" := rfl

/-- A named step is resolved (`NamedSequentSuffices.Examples`), but `LeafPolicy.sequent` does not
read its plain justification, whose conditional is an `Origin.namedSufficient` fact, nor its
plain `QED`, where `H` must be cited. -/
example : refusalWith .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSequent [("<1> SUFFICES", "<1>1. SUFFICES")]))) =
    some (.status (.byFacts false [.hypothesis "Lower"])) := by
  decide +kernel
example : refusalWith .sequent (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSequent [("<1> SUFFICES", "<1>1. SUFFICES"),
      ("  BY Gap!Lower\n", "  BY ONLY <1>1, Gap!Lower\n")]))) =
    some (.status (.byFacts false [.hypothesis "Upper", .assumption 1, .assumption 2])) := by
  decide +kernel

/-- On the `SUFFICES F` proof of `Integer.PlainSuffices.Examples`, `LeafPolicy.sequent` gives the
obligations `LeafPolicy.sufficient` gives. -/
example : (Profile.toProofWith .sequent Integer.PlainSuffices.Examples.resolved).toOption.map
      (·.scoped.map (·.obligation)) =
    some (Integer.PlainSuffices.Examples.proof.scoped.map (·.obligation)) := by rfl

end Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Examples
