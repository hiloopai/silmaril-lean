module

public import Silmaril.ProofFormats.TLA.Integer.NamedHave.Examples
public meta import Silmaril.ProofFormats.TLA.Integer.NamedHave.Examples
import Silmaril.Logic.LinArith.Integer.Thms
import Silmaril.Logic.SAT.LRAT.Thms
import Silmaril.Logic.Temporal.TLA.LeafScope.Thms
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
public meta import Lean

/-! # An unnamed `HAVE F` read with the reference's exact obligation (opt-in)

The theorem `Gap` of `Integer.Leaf.Examples`, whose goal is `flag`, with this proof in place
of its leaf:

```
<1>1. x < y => flag
  <2> HAVE x + 1 <= y /\ ~flag
  <2> QED BY Gap!Upper, Width, Small
<1> QED BY ONLY <1>1, Gap!Lower
```

tlapm at the pinned commit (`Proof.Simplify`, `Have`) rewrites the unnamed step to an unnamed
`SUFFICES ASSUME F PROVE G` whose proof is `BY ONLY` the step's own sequent: the obligation
`(F => G) => (H => G)` with the declaration domains alone, as for the named step
(`NamedHave.Examples`). After the step `Proof.Gen.prove_assertion` makes `F` visible, because
the step is unnamed: plain `BY` uses it and `ONLY` drops it. `H` is a fact nowhere.

`Have.Examples` reads the unnamed step with a stronger cut (the implicit proof proves `F` from
`H`), which stays the default. `Profile.toProofWith … (exactHave := true)` reads the same
front-end resolution exactly instead (`Steps.Tree.exactHave`):

* the implicit proof is the front end's generated leaf `BY ONLY` its generated citation
  (`FactRef.antecedent`, `Citation.antecedent`, `Origin.antecedent`), which here names the
  sequent `F => G`, built by the kernel where `F` is decided (`Steps.exactJustifying`), and
  proves the current goal `H => G`. Source cannot write that citation
  (`LeafScope.ofName_ne_antecedent`) and no other leaf has the fact in scope;
* the rest of the block proves `G` with `F` as an `Origin.had` fact (`Steps.exactHaving`):
  plain `BY` uses it under `LeafPolicy.had`, `ONLY` drops it;
* the cut is the `SUFFICES ASSUME F PROVE G` cut shared with the named step
  (`Steps.Statement.valid_of_exactHave`, `Steps.Statement.valid_of_haveCut`).

**An exact-only proof.** With `F = x + 1 <= y /\ ~flag`, the exact obligation holds (from
`x < y` and `~flag`, the sequent gives `~F`, so `~(x + 1 <= y)`, which integrality refutes),
and the proof is certified (`gap`). The default reading of the same source must prove `F` from
`x < y` alone; the valuation `x = 0, y = 1, flag = TRUE` refutes that leaf in Lean
(`stronger_invalid`), so no evidence proves the stronger reading of this proof.

**Same obligations as the named step.** Both parts have exactly the obligations of
`NamedHave.Examples.exact` (the origins differ, which obligations do not record), and the exact
reading of `Have.Examples`' proof has the named proof's implicit obligation.

Controls: default stability, `ONLY`, plain `BY` under the default policy, scope leakage,
changed goals and formulas, undecided `F` and `H`, and missing evidence.
-/

namespace Silmaril.ProofFormats.TLA.Integer.ExactHave.Examples

open Silmaril.Logic.Temporal.TLA
open Smt.Integer Smt.Integer.Leaf DataElab DataElab.Tagged Resolution
open ProofFrontEnd (FactRef ProfiledProof)
open LeafScope (Origin Citation LeafPolicy)
open Silmaril.Logic.Smt.DPLLT (Arith.checkClause Arith.Certificate Clause)
open Silmaril.Logic.SAT (LRAT.check)
open Integer.Steps.Examples (quoteResolved unbound)
open Integer.Have.Examples (withHave)

universe u

meta section

/-- The exact-only `HAVE`, in `Have.Examples`' proof, then `edits`. -/
public def withExact (edits : List (String × String)) : List (String × String) :=
  withHave (("HAVE x + 1 <= y", "HAVE x + 1 <= y /\\ ~flag") :: edits)

end

set_option maxRecDepth 8192

/-- The typed proof of a resolution under `policy`, read exactly, or the adapter's error. -/
@[expose] public def exactWith (policy : LeafPolicy) (r : Profile.ResolvedProof) :
    Except Profile.Error Steps.Proof :=
  Profile.toProofWith policy r (exactHave := true)

/-- The adapter's error for a resolution read exactly under `policy`. -/
@[expose] public def exactRefusal (policy : LeafPolicy) (r : Profile.ResolvedProof) :
    Option Profile.Error :=
  match exactWith policy r with
  | .ok _ => none
  | .error e => some e

/-! ## The proof as the shared front end resolves it -/

@[expose] public def resolved : Profile.ResolvedProof :=
  by_elab (quoteResolved Integer.Leaf.Examples.source (withExact []))

/-- The front end's resolution does not depend on the reading: the implicit proof is `BY ONLY`
the generated citation, with the domains; `<2> QED` is plain `BY` and sees `F`. -/
example : (match resolved.proof with
    | .step _ _ (.have unit _ _ _ (.leaf justStatus justUsable) (.leaf contStatus contUsable)) _ =>
      some (unit == 16 && justStatus == .byFacts true [.antecedent 16] &&
        justUsable == [.antecedent 16, .domain 5, .domain 7, .domain 9] &&
        contStatus == .byFacts false [.hypothesis "Upper", .assumption 1, .assumption 2] &&
        contUsable.contains (.had unit) && !contUsable.contains (.antecedent unit))
    | _ => none) = some true := by
  decide +kernel

/-- The typed proof, read exactly under `LeafPolicy.had`. -/
@[expose] public def proof : Steps.Proof :=
  (exactWith .had resolved).toOption.get (by decide +kernel)

public theorem same_statement : proof.statement = Integer.Leaf.Examples.leaf.statement := by rfl

@[expose] public def stepFormula : Term :=
  match proof.tree with
  | .step _ _ formula _ _ => formula
  | _ => .boolean false

@[expose] public def fact : Term :=
  match proof.tree with
  | .step _ _ _ (.exactHave fact _ _) _ => fact
  | _ => .boolean false

/-- The step is read as `Steps.Tree.exactHave`. -/
example : (match proof.tree with
    | .step 1 "1" _ (.exactHave _ (.leaf [.antecedent]) (.plain _)) (.leaf _) => true
    | _ => false) = true := by
  decide +kernel

/-- The statement the proof of `<1>1` proves: that of the named proof. -/
@[expose] public def stepStatement : Statement := Steps.asserting proof.statement stepFormula

example : stepStatement = NamedHave.Examples.stepStatement := by rfl
example : fact = NamedHave.Examples.exactFact := by rfl

/-- `H` and `G`, the sides of the step's goal. -/
@[expose] public def antecedent : Term := NamedHave.Examples.antecedent
@[expose] public def conclusion : Term := NamedHave.Examples.conclusion

/-- `F` is decided over the context before the step, so the sequent is a fact. -/
public theorem fact_decided : Steps.decides stepStatement fact = true := by decide +kernel

example : proof.scoped.length = 3 := by decide +kernel

@[expose] public def justificationLeaf : Scoped := proof.scoped[0]'(by decide +kernel)
@[expose] public def continuationLeaf : Scoped := proof.scoped[1]'(by decide +kernel)
@[expose] public def qedLeaf : Scoped := proof.scoped[2]'(by decide +kernel)

public theorem scoped_eq : proof.scoped = [justificationLeaf, continuationLeaf, qedLeaf] := by rfl

example :
    justificationLeaf.only = true ∧ continuationLeaf.only = false ∧ qedLeaf.only = true := by
  decide +kernel

/-- The implicit proof: the three `NEW` domains and the sequent, by the generated citation. -/
public theorem justification_usable : justificationLeaf.usable.map (·.origin) =
    [.domain, .domain, .domain, .antecedent] ∧
    justificationLeaf.citations = [.antecedent] := by
  decide +kernel

/-- It proves `H => G` from the sequent `F => G`: the reference's obligation. The generated
fact is the sequent, not `H`. -/
public theorem justification_statement :
    justificationLeaf.statement = Steps.exactJustifying stepStatement fact ∧
    justificationLeaf.usable.getLast?.map (·.term) = some (Steps.conditional fact conclusion) ∧
    justificationLeaf.statement.goal = Steps.conditional antecedent conclusion :=
  ⟨rfl, rfl, rfl⟩

/-- The continuation, plain `BY`: its citations, the domains and `F`, which no citation names. -/
public theorem continuation_usable : continuationLeaf.usable.map (·.origin) =
    [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain, .domain,
      .hypothesis (some "Upper"), .had] ∧
    continuationLeaf.citations =
      [.hypothesis "Gap" "Upper", .assumption "Width", .assumption "Small"] := by
  decide +kernel

public theorem continuation_statement :
    continuationLeaf.statement = Steps.exactHaving stepStatement fact ∧
    continuationLeaf.usable.getLast?.map (·.term) = some fact ∧
    continuationLeaf.statement.goal = conclusion := ⟨rfl, rfl, rfl⟩

/-- `H` is a fact of no leaf, and the generated fact is in the implicit proof's scope only:
beyond the theorem's context, each leaf's scope has only the generated sequent, `F`, or
`<1>1`. -/
example : proof.scoped.map (fun leaf =>
    (leaf.statement.facts.drop proof.statement.facts.length).map (·.origin)) =
    [[.antecedent], [.had], [.step 1 "1"]] := by
  decide +kernel

/-- The two parts have exactly the obligations of the named step's discriminating proof. -/
public theorem justification_obligation :
    justificationLeaf.obligation = NamedHave.Examples.exactJustification.obligation := by rfl
public theorem continuation_obligation :
    continuationLeaf.obligation = NamedHave.Examples.exactContinuation.obligation := by rfl
public theorem qed_obligation : qedLeaf.obligation = Have.Examples.qedLeaf.obligation := by rfl

/-- The exact reading of `Have.Examples`' own proof has the named proof's implicit obligation;
its continuation is the stronger reading's. -/
example : (exactWith .had Have.Examples.resolved).toOption.map (·.scoped.map (·.obligation)) =
    some [NamedHave.Examples.justificationLeaf.obligation,
      Have.Examples.continuationLeaf.obligation, Have.Examples.qedLeaf.obligation] := by
  rfl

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

public theorem justification_cnf : justificationAdmitted.encoding.cnf =
    NamedHave.Examples.exactJustificationAdmitted.encoding.cnf := by
  decide +kernel

public theorem continuation_cnf : continuationAdmitted.encoding.cnf =
    NamedHave.Examples.exactContinuationAdmitted.encoding.cnf := by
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

public theorem justification_refutation_checks : LRAT.check justificationCertificate.input.cnf
    NamedHave.Examples.exactJustificationRefutation = true := by
  decide +kernel

public theorem continuation_refutation_checks : LRAT.check continuationCertificate.input.cnf
    NamedHave.Examples.exactContinuationRefutation = true := by
  decide +kernel

public theorem qed_refutation_checks :
    LRAT.check qedCertificate.input.cnf Have.Examples.qedRefutation = true := by
  decide +kernel

/-- The refutation must use the sequent: without its clauses the same steps do not refute. -/
example : LRAT.check justificationCertificate.input.cnf [.add 13 [] [11, 9, 10, 12]] = false := by
  decide +kernel

/-- The implicit proof: the domains and `F => G` entail `H => G`. -/
public theorem justification_valid (policy : Policy.{u}) : justificationLeaf.Valid policy :=
  justificationCertificate.valid_of_lrat
    (fun _ hC => ⟨Integer.Steps.Examples.successorWeights,
      (List.mem_singleton.mp hC) ▸ successor_checks⟩)
    NamedHave.Examples.exactJustificationRefutation justification_refutation_checks policy

/-- The continuation: its citations, the domains and `F` entail `flag`. -/
public theorem continuation_valid (policy : Policy.{u}) : continuationLeaf.Valid policy :=
  continuationCertificate.valid_of_lrat
    (fun _ hC => ⟨Integer.Steps.Examples.integralWeights,
      (List.mem_singleton.mp hC) ▸ integral_checks⟩)
    NamedHave.Examples.exactContinuationRefutation continuation_refutation_checks policy

public theorem qed_valid (policy : Policy.{u}) : qedLeaf.Valid policy :=
  qedCertificate.valid_of_lrat (fun _ hC => nomatch hC) Have.Examples.qedRefutation
    qed_refutation_checks policy

/-- `x < y => flag`, under the theorem's context, by the exact unnamed `HAVE` cut. -/
public theorem implication_valid (policy : Policy.{u}) : stepStatement.obligation.Valid policy :=
  Steps.Statement.valid_of_exactHave
    (justification_statement.1 ▸ Scoped.valid_statement (justification_valid policy))
    (continuation_statement.1 ▸ Scoped.valid_statement (continuation_valid policy))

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
      NamedHave.Examples.exactJustificationRefutation, justification_refutation_checks⟩
  by_cases second : leaf = continuationLeaf
  · subst second
    exact ⟨continuationCertificate,
      fun _ hC => ⟨Integer.Steps.Examples.integralWeights,
        (List.mem_singleton.mp hC) ▸ integral_checks⟩,
      NamedHave.Examples.exactContinuationRefutation, continuation_refutation_checks⟩
  have : leaf = qedLeaf := by
    rcases List.mem_cons.mp member with rfl | member
    · exact absurd rfl first
    rcases List.mem_cons.mp member with rfl | member
    · exact absurd rfl second
    exact List.mem_singleton.mp member
  subst this
  exact ⟨qedCertificate, (fun _ hC => nomatch hC), Have.Examples.qedRefutation,
    qed_refutation_checks⟩

/-- The parsed theorem with the exact-only `HAVE`, from evidence for its three leaves. -/
public theorem gap (policy : Policy.{u}) : proof.Valid policy :=
  Steps.Proof.valid_of_scopedEvidence evidence policy

/-! ## Default stability: the stronger cut, refuted here -/

/-- Without the flag, the same resolution keeps the stronger reading (`Steps.Tree.have`). -/
@[expose] public def stronger : Steps.Proof :=
  (Profile.toProofWith .had resolved).toOption.get (by decide +kernel)

example : (match stronger.tree with
    | .step _ _ _ (.have _ (.leaf [.antecedent]) (.plain _)) (.leaf _) => true
    | _ => false) = true := by
  decide +kernel

/-- The flag's default is the stronger reading. -/
example : Profile.toProofWith .had resolved false = Profile.toProofWith .had resolved := rfl

@[expose] public def strongerJustification : Scoped := stronger.scoped[0]'(by decide +kernel)

/-- Its implicit proof must prove `F` from `H` and the domains alone; its generated fact is
`H`. -/
public theorem stronger_justification :
    strongerJustification.statement = Steps.justifying stepStatement fact ∧
    strongerJustification.usable.map (·.origin) = [.domain, .domain, .domain, .antecedent] ∧
    strongerJustification.usable.getLast?.map (·.term) = some antecedent ∧
    strongerJustification.statement.goal = fact :=
  ⟨rfl, by decide +kernel, rfl, rfl⟩

/-- The exact certificate is not bound to it. -/
public theorem stronger_unbound :
    some strongerJustification.obligation ≠
      some (.ok justificationCertificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

/-! ### A countervaluation of the stronger cut, checked in Lean

`x = 0, y = 1, flag = TRUE`: `x < y` holds and `x + 1 <= y /\ ~flag` does not. The assignment's
model satisfies the leaf's encoded hypotheses and its negated goal
(`Integer.not_valid_of_assignment`), so the leaf is invalid in every policy. -/

@[expose] public def strongerAdmitted : Admitted :=
  strongerJustification.admit.toOption.get (by decide +kernel)

public theorem stronger_admit : strongerJustification.admit = .ok strongerAdmitted :=
  Integer.Steps.Examples.ok_get _

/-- The leaf declares `x` and `y` as integers and `flag` as a Boolean, in that order. -/
example : strongerAdmitted.problem.context.map (·.2) = [.int, .int, .bool] := by decide +kernel

/-- `x`, the first declared constant, is `0`; `y` is `1`. -/
@[expose] public def counterInts (id : BindingId) : Int :=
  if some id = strongerAdmitted.problem.context.head?.map (·.1) then 0 else 1

/-- `flag` is `TRUE`. -/
@[expose] public def counterBools (_ : BindingId) : Bool := true

public theorem counter_sorted : ∀ q ∈ strongerAdmitted.problem.context,
    q.2 = .bool → (q.1, Kind.int) ∉ strongerAdmitted.problem.context := by
  decide +kernel

public theorem counter_sat : (strongerAdmitted.problem.assertions.all fun φ =>
    (assignmentModel strongerAdmitted.problem.context counterInts counterBools).eval φ) =
      true := by
  decide +kernel

/-- The check is not vacuous: with `x = y = 1` the model falsifies `x < y`. -/
example : (strongerAdmitted.problem.assertions.all fun φ =>
    (assignmentModel strongerAdmitted.problem.context (fun _ => 1) counterBools).eval φ) =
      false := by
  decide +kernel

/-- The stronger cut's implicit proof of this source is invalid in every policy: no evidence
proves it, while the exact reading is certified (`gap`). -/
public theorem stronger_invalid (policy : Policy.{u}) : ¬ strongerJustification.Valid policy :=
  Scoped.not_valid_of_assignment stronger_admit counter_sorted
    fun φ member => List.all_eq_true.mp counter_sat φ member

/-- The same leaf obligation as the unnamed form of `NamedHave.Examples`' discriminating
proof, whose countermodel that file only states. -/
example : (NamedHave.Examples.stronger.scoped[0]?).map (·.obligation) =
    some strongerJustification.obligation := by rfl

/-- The other two leaves are the exact reading's. -/
example : stronger.scoped.drop 1 = proof.scoped.drop 1 := by rfl

/-! ## Controls: `ONLY`, plain `BY` and scope -/

/-- `<2> QED BY ONLY Gap!Upper, Width, Small`: `ONLY` drops `F`, and the continuation's
certificate is not bound. -/
@[expose] public def only : Steps.Proof :=
  (exactWith .byOnly (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withExact [("<2> QED BY Gap!Upper", "<2> QED BY ONLY Gap!Upper")]))))
    |>.toOption.get (by decide +kernel)

example : (only.scoped[1]?).map (fun leaf => leaf.usable.map (·.origin)) =
    some [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain, .domain,
      .hypothesis (some "Upper")] := by decide +kernel

public theorem only_unbound :
    (only.scoped[1]?).map (·.obligation) ≠
      some (.ok continuationCertificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

/-- The default policy reads `BY ONLY` alone: the plain continuation is refused, read exactly
or not. No policy widening comes with the flag. -/
example : exactRefusal .byOnly resolved =
    some (.status (.byFacts false [.hypothesis "Upper", .assumption 1, .assumption 2])) := by
  decide +kernel
example : exactRefusal .sequent resolved =
    some (.status (.byFacts false [.hypothesis "Upper", .assumption 1, .assumption 2])) := by
  decide +kernel

/-- Source cannot write the generated citation. -/
example (theorems : List Surface.Ident) (name : LeafScope.Name) :
    Citation.ofName theorems name ≠ .ok .antecedent :=
  LeafScope.ofName_ne_antecedent name

/-- A later step and its nested proof see `F` but not the generated sequent; the enclosing
`QED` sees neither. -/
@[expose] public def inner : Steps.Proof :=
  (exactWith .had (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withExact [("  <2> QED BY Gap!Upper, Width, Small\n",
      "  <2>1. flag\n    <3>1. flag\n      BY Gap!Upper, Width, Small\n" ++
        "    <3> QED BY ONLY <3>1\n  <2> QED BY ONLY <2>1\n")]))))
    |>.toOption.get (by decide +kernel)

example : inner.scoped.map (fun leaf =>
    (leaf.statement.facts.drop proof.statement.facts.length).map (·.origin)) =
    [[.antecedent], [.had], [.had, .step 3 "1"], [.had, .step 2 "1"], [.step 1 "1"]] := by
  decide +kernel

/-- The nested leaf has the continuation's obligation. -/
example : (inner.scoped[1]?).map (·.obligation) = some continuationLeaf.obligation := by rfl

/-! ## Controls: changed goals and formulas -/

/-- `<1>1. x <= y => flag`: the implicit proof's goal changes; the certificate is not bound. -/
@[expose] public def changedGoal : Steps.Proof :=
  (exactWith .had (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withExact [("<1>1. x < y => flag", "<1>1. x <= y => flag")]))))
    |>.toOption.get (by decide +kernel)

public theorem changed_goal_unbound :
    (changedGoal.scoped[0]?).map (·.obligation) ≠
      some (.ok justificationCertificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

/-- `HAVE x + 2 <= y /\ ~flag`: both parts change; neither certificate is bound. -/
@[expose] public def changed : Steps.Proof :=
  (exactWith .had (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withExact [("x + 1 <= y /\\ ~flag", "x + 2 <= y /\\ ~flag")]))))
    |>.toOption.get (by decide +kernel)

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
example : exactRefusal .had (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withExact [("x + 1 <= y /\\ ~flag", "x * y < 3")]))) = some .premise := by
  decide +kernel

/-- An `H` outside the typed fragment does not block the exact reading, which proves `H => G`
itself, but the implicit proof's obligation then has no typed encoding. The stronger reading
refuses the step. -/
example : ((exactWith .had (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withExact [("<1>1. x < y => flag", "<1>1. x * y < 3 => flag")])))).toOption.bind
      (·.scoped[0]?)).map (fun leaf => leaf.admit.toOption.isSome) = some false := by
  decide +kernel
example : Integer.SequentSuffices.Examples.refusalWith .had
    (by_elab (quoteResolved Integer.Leaf.Examples.source
      (withExact [("<1>1. x < y => flag", "<1>1. x * y < 3 => flag")]))) = some .premise := by
  decide +kernel

/-! ## Controls: missing evidence -/

example : exactRefusal .had (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withExact [("<2> QED BY Gap!Upper, Width, Small", "<2> QED OMITTED")]))) =
    some (.status .omitted) := by
  decide +kernel
example : exactRefusal .had (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withExact [("<2> QED BY Gap!Upper, Width, Small", "<2> QED")]))) =
    some (.status .missing) := by
  decide +kernel
example : exactRefusal .had (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withExact [("<2> QED BY Gap!Upper, Width, Small", "<2> QED OBVIOUS")]))) =
    some (.status .obvious) := by
  decide +kernel

/-- The implicit proof is a leaf of the proof: the cut requires its evidence too. -/
example : justificationLeaf ∈ proof.scoped := by rw [scoped_eq]; exact List.mem_cons_self

end Silmaril.ProofFormats.TLA.Integer.ExactHave.Examples
