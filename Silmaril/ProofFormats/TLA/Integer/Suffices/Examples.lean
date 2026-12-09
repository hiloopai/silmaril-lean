module

public import Silmaril.ProofFormats.TLA.Integer.Steps.Examples
public meta import Silmaril.ProofFormats.TLA.Integer.Steps.Examples
import Silmaril.Logic.LinArith.Integer.Thms
import Silmaril.Logic.SAT.LRAT.Thms
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
public meta import Lean

/-! # An unnamed `SUFFICES F` in `ScopedGap`, through the shared proof front end

The theorem `Gap` of `Integer.Leaf.Examples`, whose goal is `flag`, with this proof in place
of its leaf:

```
<1> SUFFICES x + 1 <= y \/ flag
  BY ONLY Gap!Lower, Gap!Upper, Width, Small
<1> QED BY ONLY Gap!Lower
```

TLA+2 §7.4.4 (and tlapm's `Suffices` in `Proof.Gen`, as `ProofFrontEnd.resolveProof` reads
it): the step's proof, its justification, proves the current goal `flag` with `F`
(`x + 1 <= y \/ flag`) as a further usable fact; after the step, `F` is the current goal,
and it is not a fact there. `F` is a usable fact of the unnamed step, not a hypothesis: no
citation names it and `ONLY` drops it, so a `BY ONLY` justification proves `flag` from its
cited facts alone. The rest of the block, here `QED`, now proves `F`, not `flag`.

`ProofFrontEnd.prepareProofWith` resolves it under the integer `LoweringProfile`, and the
result is quoted (`resolved`). The kernel then

* converts it to a `Steps.Proof` (`Profile.toProof`), checking each leaf's selection against
  `LeafScope.usableFacts` over its own scope. The justification's scope is the theorem's
  context and `F` with `Origin.sufficient`, which `BY ONLY` drops; `QED`'s scope is the
  theorem's context, with `F` as its goal;
* certifies the justification from its usable facts (`justification_valid`: the integral gap
  of `Integer.Leaf.Examples`, re-derived for this leaf), and binds `QED` to exactly the step
  leaf of `Integer.Steps.Examples`, whose certificate proves `F` (`continuation_valid`);
* proves the theorem by the cut rule, which requires both (`gap`,
  `Steps.Statement.valid_of_suffices`). It is the theorem of `Integer.Leaf.Examples`
  (`same_statement`).

Controls: `F` is never assumed and never leaks. Changing `F` changes `QED`'s goal, and the
step certificate is not bound to it. `QED`'s goal is `F`, so the certificate of `flag` is
not bound to it. A justification that would need `F` loses it under `ONLY`, and the
certificate that uses `F` as a fact is not bound to it. `OMITTED`, `OBVIOUS`, missing and
plain `BY` justifications or continuations are refused. A citation of the unnamed step, of a
named `SUFFICES F` after the step (`NamedSuffices.Examples` reads the named step) and of a step
of the justification at `QED` are refused; a `USE` and an
assertion of a nested `SUFFICES` do not leave its justification. The other `SUFFICES` forms
and other steps stay refused, and `prepareLeafWith` is unchanged.
-/

namespace Silmaril.ProofFormats.TLA.Integer.Suffices.Examples

open Silmaril.Logic.Temporal.TLA
open Smt.Integer Smt.Integer.Leaf DataElab DataElab.Tagged Resolution
open ProofFrontEnd (FactRef StepName ProfiledProof)
open LeafScope (Origin)
open Silmaril.Logic.Smt.DPLLT (Arith.Certificate Arith.checkClause Clause)
open Silmaril.Logic.SAT (CNF LRAT.Step LRAT.check)
open Integer.Steps.Examples (quoteResolved refusedEdits leafRefusal refusal unbound)

universe u

meta section

/-- The proof of `Gap` with an unnamed `SUFFICES`. -/
public def sufficesProof : String :=
  "<1> SUFFICES x + 1 <= y \\/ flag\n  BY ONLY Gap!Lower, Gap!Upper, Width, Small\n" ++
  "<1> QED BY ONLY Gap!Lower"

/-- Replace `Gap`'s leaf proof with `proof`, then apply `edits`. -/
public def withProof (proof : String) (edits : List (String × String)) :
    List (String × String) :=
  ("BY ONLY Gap!Lower, Gap!Upper, Width, Small", proof) :: edits

/-- Replace `Gap`'s leaf proof with `sufficesProof`, then apply `edits`. -/
public def withSuffices (edits : List (String × String)) : List (String × String) :=
  withProof sufficesProof edits

/-- The justification line of `sufficesProof`. -/
public def justificationLine : String := "  BY ONLY Gap!Lower, Gap!Upper, Width, Small\n"

end

set_option maxRecDepth 8192

/-! ## The proof as the shared front end resolves it -/

@[expose] public def resolved : Profile.ResolvedProof :=
  by_elab (quoteResolved Integer.Leaf.Examples.source (withSuffices []))

/-- The theorem's context is that of the leaf proof. -/
example : resolved.context.map (·.ref) = Integer.Profile.Examples.resolved.context.map (·.ref) := by
  decide +kernel

/-- A `SUFFICES` whose justification cites `Gap!Lower`, `Gap!Upper`, `Width` and `Small`,
and whose `QED` cites `Gap!Lower`. `F` is not among the justification's usable facts:
`BY ONLY` drops it. -/
example : (match resolved.proof with
    | .sufficesFormula _ _ (.leaf justStatus justUsable) (.leaf qedStatus qedUsable) =>
      some (justStatus, justUsable, qedStatus, qedUsable)
    | _ => none) = some (
      .byFacts true [.hypothesis "Lower", .hypothesis "Upper", .assumption 1, .assumption 2],
      [.hypothesis "Lower", .hypothesis "Upper", .assumption 1, .assumption 2, .domain 5,
        .domain 7, .domain 9],
      .byFacts true [.hypothesis "Lower"],
      [.hypothesis "Lower", .domain 5, .domain 7, .domain 9]) := by
  decide +kernel

/-- The typed proof, each leaf checked against the shared selection over its own scope. -/
@[expose] public def proof : Steps.Proof :=
  (Profile.toProof resolved).toOption.get (by decide +kernel)

public theorem same_statement : proof.statement = Integer.Leaf.Examples.leaf.statement := by rfl

example : proof.leaves.length = 2 := by decide +kernel

/-- The justification's leaf. -/
@[expose] public def justificationLeaf : ByOnly := proof.leaves[0]'(by decide +kernel)

/-- The leaf of the rest of the block, `QED`. -/
@[expose] public def continuationLeaf : ByOnly := proof.leaves[1]'(by decide +kernel)

public theorem leaves_eq : proof.leaves = [justificationLeaf, continuationLeaf] := by rfl

/-- The justification's scope is the theorem's context followed by `F`, with the `SUFFICES`
origin; its goal is the theorem's goal. -/
example : justificationLeaf.statement.facts.map (·.origin) =
    resolved.context.map (·.origin) ++ [.sufficient] := by
  decide +kernel
example : justificationLeaf.statement.goal = proof.statement.goal := by rfl

/-- `F` is not usable in the justification: its usable facts, and so its obligation, are those
of the leaf proof of `Integer.Leaf.Examples`. -/
example : justificationLeaf.usable.map (·.origin) =
    [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain, .domain,
      .hypothesis (some "Lower"), .hypothesis (some "Upper")] := by
  decide +kernel

public theorem justification_obligation :
    justificationLeaf.obligation = Integer.Leaf.Examples.leaf.obligation := by
  rfl

/-- `QED` proves `F` from the theorem's context, where `F` is not a fact. It is exactly the step
leaf of `Integer.Steps.Examples`. -/
example : continuationLeaf.statement.facts.map (·.origin) = resolved.context.map (·.origin) := by
  decide +kernel
example : justificationLeaf.statement.facts.getLast?.map (·.term) =
    some continuationLeaf.statement.goal := by
  rfl

public theorem continuation_eq : continuationLeaf = Integer.Steps.Examples.stepLeaf := by rfl

/-! ## Certificates, bound to each leaf's obligation -/

@[expose] public def justificationAdmitted : Admitted :=
  justificationLeaf.admit.toOption.get (by decide +kernel)

public theorem justification_admit : justificationLeaf.admit = .ok justificationAdmitted :=
  Integer.Steps.Examples.ok_get _

/-- The justification types `d`, `x`, `y` and `flag`; it is encoded as the leaf proof is. -/
public theorem justification_cnf :
    justificationAdmitted.encoding.cnf = Integer.Leaf.Examples.directCnf := by
  decide +kernel

/-- `¬(x + 1 ≤ y) ∨ ¬(y < x + d) ∨ ¬(d ≤ 1)`. -/
@[expose] public def integral : Clause justificationAdmitted.encoding.atoms :=
  [⟨⟨3, by decide +kernel⟩, false⟩, ⟨⟨1, by decide +kernel⟩, false⟩,
    ⟨⟨0, by decide +kernel⟩, false⟩]

@[expose] public def justificationCertificate : Certificate justificationLeaf :=
  .ofAdmit justification_admit [integral]

public theorem integral_checks :
    Arith.checkClause leafKey _ integral Integer.Leaf.Examples.weights = true := by
  decide +kernel

public theorem justification_refutation_checks :
    LRAT.check justificationCertificate.input.cnf Integer.Leaf.Examples.refutation = true := by
  decide +kernel

/-- The justification: its usable facts, without `F`, entail `flag`. -/
public theorem justification_valid (policy : Policy.{u}) : justificationLeaf.Valid policy :=
  justificationCertificate.valid_of_lrat
    (fun _ hC => ⟨Integer.Leaf.Examples.weights, (List.mem_singleton.mp hC) ▸ integral_checks⟩)
    Integer.Leaf.Examples.refutation justification_refutation_checks policy

/-- The continuation: `Gap!Lower` entails `F`, by the step certificate of
`Integer.Steps.Examples`, which is bound to exactly this leaf. -/
public theorem continuation_valid (policy : Policy.{u}) : continuationLeaf.Valid policy :=
  continuation_eq ▸ Integer.Steps.Examples.step_valid policy

/-- The parsed theorem, by the cut rule from both certified leaves. -/
public theorem gap (policy : Policy.{u}) : proof.Valid policy :=
  Steps.Proof.valid_of_leaves fun leaf member => by
    rw [leaves_eq] at member
    rcases List.mem_cons.mp member with rfl | member
    · exact justification_valid policy
    · rcases List.mem_singleton.mp member with rfl
      exact continuation_valid policy

/-! ## Controls: the remaining goal is `F`, and `F` is established, not assumed -/

/-- `QED`'s goal is `F`, not `flag`: the certificate of `flag` is not bound to it. -/
public theorem goal_unbound :
    (some continuationLeaf).map (·.obligation) ≠
      some (.ok Integer.Leaf.Examples.certificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

/-- `x + 2 <= y \/ flag` for `F`: `QED` changes, and the step certificate is not bound to it.
The leaf is invalid: `x = 0, y = 1, flag = FALSE`. The justification's obligation does not
change: `F` is not usable there. -/
@[expose] public def changed : Steps.Proof :=
  (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSuffices [("SUFFICES x + 1 <= y", "SUFFICES x + 2 <= y")])))).toOption.get
    (by decide +kernel)

public theorem changed_continuation_unbound :
    (changed.leaves[1]?).map (·.obligation) ≠
      some (.ok Integer.Steps.Examples.stepCertificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

example : (changed.leaves[0]?).map (·.obligation) = some justificationLeaf.obligation := by
  rfl

/-- The justification without `Gap!Lower` would need `F`, which `BY ONLY` drops: its usable
facts lack it, and the certificate that uses `F` as a fact (the `QED` certificate of
`Integer.Steps.Examples`) is not bound to it. The leaf is invalid:
`x = y = 0, d = 1, flag = FALSE`. -/
@[expose] public def uncited : Steps.Proof :=
  (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSuffices [(justificationLine, "  BY ONLY Gap!Upper, Width, Small\n")])))).toOption.get
    (by decide +kernel)

example : (uncited.leaves[0]?).map (fun leaf => leaf.usable.map (·.origin)) =
    some [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain, .domain,
      .hypothesis (some "Upper")] := by decide +kernel

public theorem uncited_unbound :
    (uncited.leaves[0]?).map (·.obligation) ≠
      some (.ok Integer.Steps.Examples.qedCertificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

/-- Plain `BY` makes `F` usable in the justification (`FactRef.sufficient`), as in `prepare`;
the default adapter refuses the leaf. `Integer.PlainSuffices.Examples` reads such a leaf under
`LeafScope.LeafPolicy.sufficient`. -/
@[expose] public def plain : Profile.ResolvedProof :=
  by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSuffices [(justificationLine, "  BY Gap!Lower, Gap!Upper, Width, Small\n")]))

example : (match plain.proof with
    | .sufficesFormula unit _ (.leaf _ usable) _ => usable.contains (.sufficient unit)
    | _ => false) = true := by decide +kernel
example : (refusal plain).isSome = true := by decide +kernel

/-- An `OMITTED`, `OBVIOUS` or missing justification is refused, not assumed. -/
example : refusal (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSuffices [(justificationLine, "  OMITTED\n")]))) = some (.status .omitted) := by
  decide +kernel
example : refusal (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSuffices [(justificationLine, "  OBVIOUS\n")]))) = some (.status .obvious) := by
  decide +kernel
example : refusal (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSuffices [(justificationLine, "")]))) = some (.status .missing) := by
  decide +kernel

/-- So is an `OMITTED` or `OBVIOUS` continuation: `F` must be proved. -/
example : refusal (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSuffices [("QED BY ONLY Gap!Lower", "QED OMITTED")]))) = some (.status .omitted) := by
  decide +kernel
example : refusal (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSuffices [("QED BY ONLY Gap!Lower", "QED OBVIOUS")]))) = some (.status .obvious) := by
  decide +kernel

/-! ## Controls: scope -/

/-- The unnamed step has no name to cite. A named `SUFFICES F` is resolved
(`NamedSuffices.Examples`), but its name is not in scope after the step. -/
example : (by_elab (refusedEdits Integer.Leaf.Examples.source
    (withSuffices [(justificationLine, "  BY ONLY Gap!Lower, Gap!Upper, Width, Small, <1>1\n")]))
    : String) = "stepNotInScope <1>1" := rfl
example : (by_elab (refusedEdits Integer.Leaf.Examples.source
    (withSuffices [("<1> SUFFICES", "<1>1. SUFFICES"),
      ("<1> QED BY ONLY Gap!Lower", "<1> QED BY ONLY <1>1, Gap!Lower")])) : String) =
    "stepNotInScope <1>1" := rfl

/-- A step of the justification's proof is not in scope after the `SUFFICES`. -/
example : (by_elab (refusedEdits Integer.Leaf.Examples.source
    (withSuffices [("<1> QED BY ONLY Gap!Lower", "<1> QED BY ONLY <2>1"),
      (justificationLine, "  <2>1. x < y \\/ flag\n    BY ONLY Gap!Lower\n" ++
        "  <2> QED BY ONLY Gap!Lower, Gap!Upper, Width, Small\n")])) : String) =
    "stepNotInScope <2>1" := rfl

/-- A `USE` inside the justification does not reach `QED`; at the block level it does. -/
@[expose] public def usedInside : Profile.ResolvedProof :=
  by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSuffices [("<1> QED BY ONLY", "<1> QED BY"), (justificationLine,
      "  <2> USE Spare\n  <2> QED BY ONLY Gap!Lower, Gap!Upper, Width, Small\n")]))

@[expose] public def usedOutside : Profile.ResolvedProof :=
  by_elab (quoteResolved Integer.Leaf.Examples.source
    (withSuffices [("<1> QED BY ONLY", "<1> USE Spare\n<1> QED BY")]))

def qedUsable (r : Profile.ResolvedProof) : List FactRef :=
  match r.proof with
  | .sufficesFormula _ _ _ (.leaf _ usable) => usable
  | _ => []

example : (qedUsable usedInside).contains (.assumption 3) = false := by decide +kernel
example : (qedUsable usedOutside).contains (.assumption 3) = true := by decide +kernel

/-- A `SUFFICES` in a step's proof: its assertion is a fact of its justification only, not of
its continuation nor of the enclosing `QED`. Each leaf proves the goal of its own scope. -/
@[expose] public def nested : Steps.Proof :=
  (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withProof ("<1>1. x + 1 <= y \\/ flag\n  <2> SUFFICES x < y \\/ flag\n" ++
      "    BY ONLY Gap!Lower\n  <2> QED BY ONLY Gap!Lower\n" ++
      "<1> QED BY ONLY <1>1, Gap!Upper, Width, Small") [])))).toOption.get (by decide +kernel)

example : nested.leaves.map (fun leaf =>
    (leaf.statement.facts.filter (fun fact => fact.origin matches .sufficient | .step ..)).map
      (·.origin)) =
    [[.sufficient], [], [.step 1 "1"]] := by decide +kernel

/-- Steps before the `SUFFICES` are in scope in both its justification and the rest. -/
@[expose] public def earlier : Steps.Proof :=
  (Profile.toProof (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withProof ("<1>1. x + 1 <= y \\/ flag\n  BY ONLY Gap!Lower\n" ++
      "<1> SUFFICES x + 1 <= y \\/ flag\n  BY ONLY <1>1, Gap!Upper, Width, Small\n" ++
      "<1> QED BY ONLY <1>1") [])))).toOption.get (by decide +kernel)

example : earlier.leaves.map (fun leaf => leaf.usable.filter (·.origin matches .step ..)
    |>.map (·.origin)) = [[], [.step 1 "1"], [.step 1 "1"]] := by decide +kernel

/-! ## Controls: the default paths are unchanged -/

/-- `prepareLeafWith` still refuses a structured proof. -/
example : (by_elab (leafRefusal Integer.Leaf.Examples.source (withSuffices [])) : String) =
    "structuredProof 4" := rfl

/-- The other `SUFFICES` forms and other steps are still refused. (A named `CASE` is admitted
by `Integer.Case.Examples`.) -/
example : (by_elab (refusedEdits Integer.Leaf.Examples.source
    (withSuffices [("SUFFICES x + 1 <= y \\/ flag", "SUFFICES ASSUME NEW z \\in Int PROVE x + 1 <= y")]))
    : String) = "unsupportedStep 4" := rfl
example : (by_elab (refusedEdits Integer.Leaf.Examples.source
    (withProof "<1> PICK z \\in Int : z = x\n  BY ONLY Gap!Lower\n<1> QED BY ONLY Gap!Lower" []))
    : String) =
    "unsupportedStep 4" := rfl

end Silmaril.ProofFormats.TLA.Integer.Suffices.Examples
