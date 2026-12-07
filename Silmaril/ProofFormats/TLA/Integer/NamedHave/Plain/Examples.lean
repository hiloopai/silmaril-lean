module

public import Silmaril.ProofFormats.TLA.Integer.NamedHave.Examples
public meta import Silmaril.ProofFormats.TLA.Integer.NamedHave.Examples
import Silmaril.Logic.LinArith.Integer.Thms
import Silmaril.Logic.SAT.LRAT.Thms
import Silmaril.Logic.Temporal.TLA.LeafScope.Thms
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
public meta import Lean

/-! # Plain `BY` in the continuation of a named `<n>l. HAVE F` (opt-in)

The discriminating proof of `NamedHave.Examples` (`F = x + 1 <= y /\ ~flag`), with its
continuation written as plain `BY`:

```
<1>1. x < y => flag
  <2>h. HAVE x + 1 <= y /\ ~flag
  <2> QED BY <2>h, Gap!Upper, Width, Small
<1> QED BY ONLY <1>1, Gap!Lower
```

**Reference audit** (tlapm `f0757214`, TLA+2 §7.6.2). The step is the named
`SUFFICES ASSUME F PROVE G` (`Proof.Simplify`, `Have`), and `prove_assertion ~suffices:true`
adds `F` to the rest of the block as a `Hidden` fact because the step is named. A hidden fact
is used only when made visible again: `BY f₁, …, fₙ` is simplified to `USE f₁ … USE fₙ`
before its `OBVIOUS` leaf, and `USE f` adds `f` as a `Visible` fact (`Proof.Gen.gen_step`,
`Use`). So `F` is used by plain `BY <2>h, …` (explicit citation) and by plain `BY …` after an
active `USE <2>h`; `HIDE <2>h` hides the `USE`d fact again (`set_expr Hidden`); `BY ONLY` and
`USE ONLY` add `Forget n`, which hides every visible fact but the ones just cited, so `ONLY`
ignores an uncited `USE`d fact. A `USE` inside a step's proof does not reach the rest of the
block, and nothing reaches the enclosing block.

**What the client admits** (`LeafScope.LeafPolicy.namedHad`, opt-in). Under that policy the
adapter tags `F` in the rest of the block `Origin.namedHad 2 "h"` (`Steps.Tree.namedHad`,
`Steps.namedHaving`), which only `<2>h` cites (`Citation.namedHad`), and reads plain `BY` only
in a scope that has such a fact (`LeafScope.reads_namedHad`). A `USE`d `<2>h` that the leaf does
not cite is read as the citation it stands for (`LeafPolicy.useCitations`); any other `USE`d
fact is still compared with the shared rule and refused (`Error.selection`), and under `ONLY`
no `USE`d fact is read. The selected facts are therefore a domain, a fact the context makes
usable, a fact the source cites, or `F` reported `USE`d (`LeafScope.mem_usableFacts_using`).
Every earlier policy keeps `Origin.step` and the tree `Steps.Tree.namedHave`, so its
obligations and refusals are unchanged.

Fixtures (each a compiled source edit read by the kernel):

* **Cited** (`cited`, `cited_gap`): the proof above. Its three leaves have exactly the
  obligations of `NamedHave.Examples.exact`, whose evidence is reused, so the dependent proof is
  certified.
* **Used** (`used`, `used_gap`): `<2> USE <2>h` then plain `BY Gap!Upper, Width, Small`. The
  same obligations, certified the same way. `USE Spare` then `USE ONLY <2>h` gives them too.
* **Absent** (`absent`): plain `BY Gap!Upper, Width, Small` without `<2>h` or `USE`. The leaf
  is read without `F`, and the valuation `d = 1, x = y = 0, flag = FALSE` refutes it in Lean
  (`absent_invalid`): no evidence proves it, so `F` is not silently added.
* **Hidden** (`hidden`): `USE <2>h`, `HIDE <2>h`, then plain `BY`: the absent obligations.
  Citing `<2>h` after the `HIDE` gives the cited ones back.
* **`ONLY`**: `USE <2>h` then `BY ONLY Gap!Upper, Width, Small` drops `F` (the absent
  obligation, read as `BY ONLY`).
* **Other active facts**: a `USE`d module assumption or a `USE`d ordinary step under plain
  `BY` is refused (`Error.selection`), not admitted.
* **Nested leakage**: a `USE <2>h` inside a later step's proof reaches that proof's plain leaf,
  but not the `QED` after it; a plain `<1> QED` is outside every `HAVE` scope and refused.
* **Unchanged**: every earlier policy refuses the plain continuations as before and reads
  `NamedHave.Examples`' proofs with the same trees and obligations.
-/

namespace Silmaril.ProofFormats.TLA.Integer.NamedHave.Plain.Examples

open Silmaril.Logic.Temporal.TLA
open Smt.Integer Smt.Integer.Leaf DataElab DataElab.Tagged Resolution
open ProofFrontEnd (FactRef ProfiledProof)
open LeafScope (Origin Citation LeafPolicy)
open Silmaril.Logic.SAT (LRAT.check)
open Integer.Steps.Examples (quoteResolved unbound)
open Integer.NamedHave.Examples (withExact)
open Integer.SequentSuffices.Examples (refusalWith)

universe u

set_option maxRecDepth 8192

/-- The typed proof of a resolution under `LeafPolicy.namedHad`, or the adapter's error. -/
@[expose] public def plainWith (r : Profile.ResolvedProof) : Except Profile.Error Steps.Proof :=
  Profile.toProofWith .namedHad r

/-! ## Reusing evidence across leaves with the same obligation -/

/-- Evidence for a leaf is evidence for any leaf with the same obligation: a certificate is
bound to the obligation, not to the leaf's citations. -/
@[expose] public def transfer {a b : Scoped} (same : b.obligation = a.obligation)
    (evidence : Steps.ScopedEvidence a) : Steps.ScopedEvidence b :=
  ⟨⟨evidence.certificate.input, same.trans evidence.certificate.bound⟩, evidence.weights,
    evidence.refutation, evidence.refutes⟩

/-- Evidence for the leaves of `ys` gives evidence for the leaves of `xs`, when both lists have
the same obligations in order. -/
@[expose] public noncomputable def evidenceOf {xs ys : List Scoped}
    (same : xs.map (·.obligation) = ys.map (·.obligation))
    (evidence : ∀ leaf ∈ ys, Steps.ScopedEvidence leaf) :
    ∀ leaf ∈ xs, Steps.ScopedEvidence leaf := by
  induction xs generalizing ys with
  | nil => exact fun _ member => absurd member List.not_mem_nil
  | cons x xs ih =>
    cases ys with
    | nil => exact absurd same (by simp)
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at same
      intro leaf member
      by_cases first : leaf = x
      · subst first
        exact transfer same.1 (evidence y List.mem_cons_self)
      · exact ih same.2 (fun l m => evidence l (List.mem_cons_of_mem _ m)) leaf
          ((List.mem_cons.mp member).resolve_left first)

/-! ## Cited: plain `BY <2>h, …` -/

@[expose] public def citedResolved : Profile.ResolvedProof :=
  by_elab (quoteResolved Integer.Leaf.Examples.source
    (withExact [("<2> QED BY ONLY <2>h,", "<2> QED BY <2>h,")]))

/-- The front end resolves a plain leaf that cites `<2>h`; it does not depend on the policy. -/
example : (match citedResolved.proof with
    | .step _ _ (.namedHave _ _ _ _ _ (.leaf justStatus _) (.leaf contStatus contUsable)) _ =>
      some (justStatus == .byFacts true [.step ⟨2, "h"⟩] &&
        contStatus ==
          .byFacts false [.step ⟨2, "h"⟩, .hypothesis "Upper", .assumption 1, .assumption 2] &&
        contUsable.contains (.step ⟨2, "h"⟩))
    | _ => none) = some true := by
  decide +kernel

/-- The typed proof under `LeafPolicy.namedHad`. -/
@[expose] public def cited : Steps.Proof := (plainWith citedResolved).toOption.get (by decide +kernel)

/-- The step is read as `Steps.Tree.namedHad`: the implicit proof is the generated `BY ONLY <2>h`
(the sequent, `Origin.step`), and the continuation is plain `BY`, citing `F` by
`Citation.namedHad`. -/
example : (match cited.tree with
    | .step 1 "1" _ (.namedHad 2 "h" _ (.leaf [.step 2 "h"])
        (.plain [.namedHad 2 "h", .hypothesis "Gap" "Upper", .assumption "Width",
          .assumption "Small"])) (.leaf _) => true
    | _ => false) = true := by
  decide +kernel

example : cited.scoped.length = 3 := by decide +kernel

@[expose] public def citedContinuation : Scoped := cited.scoped[1]'(by decide +kernel)

/-- The continuation uses its citations, the domains and `F`, tagged `Origin.namedHad`. -/
public theorem cited_usable : citedContinuation.only = false ∧
    citedContinuation.usable.map (·.origin) =
      [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain, .domain,
        .hypothesis (some "Upper"), .namedHad 2 "h"] := by
  decide +kernel

/-- It proves `G` from `F`, as the default reading's continuation does, up to `F`'s origin. -/
public theorem cited_statement :
    citedContinuation.statement =
      Steps.namedHaving NamedHave.Examples.stepStatement 2 "h" NamedHave.Examples.exactFact := by
  rfl

/-- Beyond the theorem's context, the scopes have the sequent (`Origin.step`), `F`
(`Origin.namedHad`) and `<1>1`; `H` is a fact of no leaf. -/
example : cited.scoped.map (fun leaf =>
    (leaf.statement.facts.drop cited.statement.facts.length).map (·.origin)) =
    [[.step 2 "h"], [.namedHad 2 "h"], [.step 1 "1"]] := by
  decide +kernel

/-- The three leaves have the obligations of the `BY ONLY` discriminating proof. -/
public theorem cited_obligations :
    cited.scoped.map (·.obligation) = NamedHave.Examples.exact.scoped.map (·.obligation) := by
  rfl

/-- The parsed theorem, with a plain continuation that cites `<2>h`, from the evidence of the
`BY ONLY` proof: the dependent proof is certified. -/
public theorem cited_gap (policy : Policy.{u}) : cited.Valid policy :=
  Steps.Proof.valid_of_scopedEvidence
    (evidenceOf cited_obligations NamedHave.Examples.exactEvidence) policy

/-- No earlier policy reads the plain continuation: they keep `Origin.step`. -/
example : [LeafPolicy.byOnly, .sufficient, .sequent, .had].all (fun policy =>
    refusalWith policy citedResolved ==
      some (.status (.byFacts false [.step ⟨2, "h"⟩, .hypothesis "Upper", .assumption 1,
        .assumption 2]))) := by
  decide +kernel

/-! ## Used: `USE <2>h`, then plain `BY` -/

@[expose] public def usedResolved : Profile.ResolvedProof :=
  by_elab (quoteResolved Integer.Leaf.Examples.source
    (withExact [("  <2> QED BY ONLY <2>h, ", "  <2> USE <2>h\n  <2> QED BY ")]))

/-- The front end reports `<2>h` usable at the plain leaf, which does not cite it. -/
example : (match usedResolved.proof with
    | .step _ _ (.namedHave _ _ _ _ _ _ (.leaf contStatus contUsable)) _ =>
      some (contStatus == .byFacts false [.hypothesis "Upper", .assumption 1, .assumption 2] &&
        contUsable.contains (.step ⟨2, "h"⟩))
    | _ => none) = some true := by
  decide +kernel

@[expose] public def used : Steps.Proof := (plainWith usedResolved).toOption.get (by decide +kernel)

/-- The `USE`d `<2>h` is read as the citation it stands for, after the source's citations. -/
example : (match used.tree with
    | .step _ _ _ (.namedHad 2 "h" _ _
        (.plain [.hypothesis "Gap" "Upper", .assumption "Width", .assumption "Small",
          .namedHad 2 "h"])) _ => true
    | _ => false) = true := by
  decide +kernel

/-- Same usable facts and obligations as the cited form. -/
example : (used.scoped[1]?).map (fun leaf => leaf.usable.map (·.origin)) =
    some (citedContinuation.usable.map (·.origin)) := by
  decide +kernel

public theorem used_obligations :
    used.scoped.map (·.obligation) = NamedHave.Examples.exact.scoped.map (·.obligation) := by
  rfl

public theorem used_gap (policy : Policy.{u}) : used.Valid policy :=
  Steps.Proof.valid_of_scopedEvidence
    (evidenceOf used_obligations NamedHave.Examples.exactEvidence) policy

/-- The earlier policies refuse it as before (`NamedHave.Examples`): reading it would need the
`USE`d step. -/
example : [LeafPolicy.byOnly, .sufficient, .sequent, .had].all (fun policy =>
    refusalWith policy usedResolved ==
      some (.status (.byFacts false [.hypothesis "Upper", .assumption 1, .assumption 2]))) := by
  decide +kernel

/-- `USE ONLY <2>h` after `USE Spare` drops the assumption and keeps `F`: the same obligations. -/
example : (plainWith (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withExact [("  <2> QED BY ONLY <2>h, ",
      "  <2> USE Spare\n  <2> USE ONLY <2>h\n  <2> QED BY ")])))).toOption.map
      (·.scoped.map (·.obligation)) = some (cited.scoped.map (·.obligation)) := by
  rfl

/-! ## Absent: plain `BY` without `<2>h` -/

@[expose] public def absent : Steps.Proof :=
  (plainWith (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withExact [("<2> QED BY ONLY <2>h, ", "<2> QED BY ")]))))
    |>.toOption.get (by decide +kernel)

@[expose] public def absentContinuation : Scoped := absent.scoped[1]'(by decide +kernel)

/-- `F` is in the leaf's scope but not usable: no source citation and no `USE`. -/
public theorem absent_usable : absentContinuation.only = false ∧
    absentContinuation.citations =
      [.hypothesis "Gap" "Upper", .assumption "Width", .assumption "Small"] ∧
    absentContinuation.statement.facts.any (·.origin == .namedHad 2 "h") = true ∧
    absentContinuation.usable.map (·.origin) =
      [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain, .domain,
        .hypothesis (some "Upper")] := by
  decide +kernel

/-- The cited continuation's certificate is not bound to it. -/
public theorem absent_unbound :
    some absentContinuation.obligation ≠
      some (.ok NamedHave.Examples.exactContinuationCertificate.input.admitted.obligation) :=
  unbound (by decide +kernel) (by decide +kernel)

/-! ### A countervaluation of the absent continuation, checked in Lean

`d = 1, x = y = 0, flag = FALSE`: `d \in Int`, `d <= 1` and `Gap!Upper` (`y < x + d \/ flag`)
hold, the domains hold, and `flag` does not. `F` would exclude it (`x + 1 <= y` fails). -/

@[expose] public def absentAdmitted : Admitted :=
  absentContinuation.admit.toOption.get (by decide +kernel)

public theorem absent_admit : absentContinuation.admit = .ok absentAdmitted :=
  Integer.Steps.Examples.ok_get _

/-- The leaf declares `d`, `x` and `y` as integers and `flag` as a Boolean, in that order. -/
example : absentAdmitted.problem.context.map (·.2) = [.int, .int, .int, .bool] := by
  decide +kernel

/-- `d`, the first declared constant, is `1`; `x` and `y` are `0`. -/
@[expose] public def counterInts (id : BindingId) : Int :=
  if some id = absentAdmitted.problem.context.head?.map (·.1) then 1 else 0

/-- `flag` is `FALSE`. -/
@[expose] public def counterBools (_ : BindingId) : Bool := false

public theorem counter_sorted : ∀ q ∈ absentAdmitted.problem.context,
    q.2 = .bool → (q.1, Kind.int) ∉ absentAdmitted.problem.context := by
  decide +kernel

public theorem counter_sat : (absentAdmitted.problem.assertions.all fun φ =>
    (assignmentModel absentAdmitted.problem.context counterInts counterBools).eval φ) = true := by
  decide +kernel

/-- The check is not vacuous: with `d = 0` as well, `Gap!Upper` fails. -/
example : (absentAdmitted.problem.assertions.all fun φ =>
    (assignmentModel absentAdmitted.problem.context (fun _ => 0) counterBools).eval φ) =
      false := by
  decide +kernel

/-- Without `F` the continuation is invalid in every policy: reading plain `BY` never adds the
hidden `F`. -/
public theorem absent_invalid (policy : Policy.{u}) : ¬ absentContinuation.Valid policy :=
  Scoped.not_valid_of_assignment absent_admit counter_sorted
    fun φ member => List.all_eq_true.mp counter_sat φ member

/-! ## `HIDE` and `ONLY` -/

/-- `USE <2>h` then `HIDE <2>h`: the `USE` is revoked, and the leaf is the absent one. -/
@[expose] public def hidden : Steps.Proof :=
  (plainWith (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withExact [("  <2> QED BY ONLY <2>h, ",
      "  <2> USE <2>h\n  <2> HIDE <2>h\n  <2> QED BY ")]))))
    |>.toOption.get (by decide +kernel)

public theorem hidden_obligations :
    hidden.scoped.map (·.obligation) = absent.scoped.map (·.obligation) := by
  rfl

example : (hidden.scoped[1]?).map (·.citations) = some absentContinuation.citations := by
  decide +kernel

/-- A citation after the `HIDE` still uses `F`: the cited obligations. -/
example : (plainWith (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withExact [("  <2> QED BY ONLY <2>h, ",
      "  <2> USE <2>h\n  <2> HIDE <2>h\n  <2> QED BY <2>h, ")])))).toOption.map
      (·.scoped.map (·.obligation)) = some (cited.scoped.map (·.obligation)) := by
  rfl

/-- `USE <2>h` then `BY ONLY Gap!Upper, Width, Small`: `ONLY` ignores the `USE`d fact. -/
@[expose] public def usedOnly : Steps.Proof :=
  (plainWith (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withExact [("  <2> QED BY ONLY <2>h, ", "  <2> USE <2>h\n  <2> QED BY ONLY ")]))))
    |>.toOption.get (by decide +kernel)

example : (usedOnly.scoped[1]?).map (fun leaf => (leaf.only, leaf.citations)) =
    some (true, [.hypothesis "Gap" "Upper", .assumption "Width", .assumption "Small"]) := by
  decide +kernel

public theorem used_only_obligations :
    usedOnly.scoped.map (·.obligation) = absent.scoped.map (·.obligation) := by
  rfl

/-- The `BY ONLY` proof of `NamedHave.Examples` reads the same under the new policy. -/
example : (plainWith NamedHave.Examples.exactResolved).toOption.map
    (·.scoped.map (·.obligation)) = some (NamedHave.Examples.exact.scoped.map (·.obligation)) := by
  rfl

/-! ## Other active facts are not admitted -/

/-- A `USE`d module assumption under plain `BY`: the front end's selection has it, the shared
rule does not, and the policy does not retain it. Refused, not weakened. -/
example : refusalWith .namedHad (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withExact [("  <2> QED BY ONLY <2>h, ", "  <2> USE <2>h, Spare\n  <2> QED BY ")]))) =
    some .selection := by
  decide +kernel

/-- A `USE`d ordinary step under plain `BY`: refused for the same reason. -/
example : refusalWith .namedHad (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withExact [("  <2> QED BY ONLY <2>h, Gap!Upper, Width, Small\n",
      "  <2>1. flag\n    BY ONLY <2>h, Gap!Upper, Width, Small\n" ++
        "  <2> USE <2>1\n  <2> QED BY Gap!Upper\n")]))) =
    some .selection := by
  decide +kernel

/-! ## Nested leakage -/

/-- `USE <2>h` inside the proof of a later step `<2>1` reaches that proof's plain leaf, but not
the plain `QED` after the step, which cites only `<2>1`. -/
@[expose] public def nested : Steps.Proof :=
  (plainWith (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withExact [("  <2> QED BY ONLY <2>h, Gap!Upper, Width, Small\n",
      "  <2>1. flag\n    <3> USE <2>h\n    <3> QED BY Gap!Upper, Width, Small\n" ++
        "  <2> QED BY <2>1\n")]))))
    |>.toOption.get (by decide +kernel)

example : (nested.scoped.drop 1).map (fun leaf =>
    (leaf.only, leaf.citations, leaf.usable.map (·.origin))) =
    [(false, [.hypothesis "Gap" "Upper", .assumption "Width", .assumption "Small",
        .namedHad 2 "h"],
      [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain, .domain,
        .hypothesis (some "Upper"), .namedHad 2 "h"]),
      (false, [.step 2 "1"], [.domain, .domain, .domain, .step 2 "1"]),
      (true, [.step 1 "1", .hypothesis "Gap" "Lower"],
        [.domain, .domain, .domain, .hypothesis (some "Lower"), .step 1 "1"])] := by
  decide +kernel

/-- The nested leaf has the cited continuation's obligation. -/
example : (nested.scoped[1]?).map (·.obligation) = some citedContinuation.obligation := by rfl

/-- `F` is in scope at `<2> QED BY <2>1` but not usable there. -/
example : (nested.scoped[2]?).map (fun leaf =>
    (leaf.statement.facts.any (·.origin == .namedHad 2 "h"),
      leaf.usable.any (·.origin == .namedHad 2 "h"))) = some (true, false) := by
  decide +kernel

/-- A plain `<1> QED` is outside the step's block: no `.namedHad` fact is in its scope, so the
policy does not read it, even with `USE <2>h` in the block. -/
example : refusalWith .namedHad (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withExact [("  <2> QED BY ONLY <2>h,", "  <2> USE <2>h\n  <2> QED BY ONLY <2>h,"),
      ("<1> QED BY ONLY <1>1,", "<1> QED BY <1>1,")]))) =
    some (.status (.byFacts false [.step ⟨1, "1"⟩, .hypothesis "Lower"])) := by
  decide +kernel

/-! ## Earlier policies and examples are unchanged -/

/-- Every earlier policy reads `NamedHave.Examples`' proof as `Steps.Tree.namedHave`, with the
same obligations as `toProof`. -/
example : [LeafPolicy.byOnly, .sufficient, .sequent, .had].all (fun policy =>
    match (Profile.toProofWith policy NamedHave.Examples.resolved).toOption.map (·.tree) with
    | some (Steps.Tree.step _ _ _ (.namedHave 2 "h" _ _ _) _) => true
    | _ => false) := by
  decide +kernel

example : (Profile.toProofWith .had NamedHave.Examples.resolved).toOption.map
    (·.scoped.map (·.obligation)) = some (NamedHave.Examples.proof.scoped.map (·.obligation)) := by
  rfl

/-- `LeafPolicy.namedHad` reads no plain leaf outside a named `HAVE` block: the unnamed proofs'
plain continuations are refused under it. -/
example : refusalWith .namedHad Integer.Have.Examples.resolved =
    some (.status (.byFacts false [.hypothesis "Upper", .assumption 1, .assumption 2])) := by
  decide +kernel

/-- The earlier policies retain no `USE`d fact (`LeafScope.useCitations_earlier`). -/
example (used : List Origin) (only : Bool) :
    [LeafPolicy.byOnly, .sufficient, .sequent, .had].all
      (·.useCitations id only used = []) :=
  LeafScope.useCitations_earlier id only used

end Silmaril.ProofFormats.TLA.Integer.NamedHave.Plain.Examples
