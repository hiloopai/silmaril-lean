module

public import Silmaril.ProofFormats.TLA.Integer.ExactHave.Examples
public import Silmaril.ProofFormats.TLA.Integer.NamedHave.Plain.Examples
public meta import Silmaril.ProofFormats.TLA.Integer.ExactHave.Examples
public meta import Silmaril.ProofFormats.TLA.Integer.NamedHave.Plain.Examples
import Silmaril.Logic.LinArith.Integer.Thms
import Silmaril.Logic.SAT.LRAT.Thms
import Silmaril.Logic.Temporal.TLA.LeafScope.Thms
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
public meta import Lean

/-! # Unnamed and named `HAVE` cuts in one proof, under one composed policy (opt-in)

No single earlier policy reads both kinds of plain continuation: `LeafPolicy.had` reads plain
`BY` where an unnamed `HAVE` formula is in scope but keeps a named step's formula as an ordinary
`Origin.step` and retains no `USE`d fact, and `LeafPolicy.namedHad` reads plain `BY` only where
a named `HAVE` formula is in scope. Their composition `LeafPolicy.had.or .namedHad`
(`LeafScope.LeafPolicy.or`) reads exactly the leaves one of them reads
(`LeafScope.reads_or`, `LeafScope.reads_had_or_namedHad`) and retains exactly the `USE`d facts
one of them retains (`LeafScope.retained_or`). With `exactHave := true` an unnamed `HAVE` gets
the reference's exact obligation (`Steps.Tree.exactHave`), and a named one gets
`Steps.Tree.namedHad`. Nothing else changes: the adapter, the trees and the earlier policies
are those of `ExactHave.Examples` and `NamedHave.Plain.Examples`.

**Consecutive cuts** (`consecutive`). Two steps of the same block, each closed by a `HAVE` cut:

```
<1>1. x < y => flag
  <2> HAVE x + 1 <= y /\ ~flag
  <2> QED BY Gap!Upper, Width, Small
<1>2. x < y => flag
  <2>h. HAVE x + 1 <= y /\ ~flag
  <2> USE <2>h
  <2> QED BY Gap!Upper, Width, Small
<1> QED BY ONLY <1>1, Gap!Lower
```

The first plain leaf uses the unnamed formula, which is visible after an unnamed step; the second
uses the named formula, which is hidden after a named step and made visible by `USE <2>h`
(tlapm `f0757214`, `Proof.Simplify` `Have`, `Proof.Gen.prove_assertion` and `gen_step`). Every
earlier policy refuses one of the two leaves. The composed policy reads both, and the five
leaves have exactly the obligations of `ExactHave.Examples`' three leaves (implicit proof,
continuation, implicit proof, continuation, `QED`), so that evidence is transferred
(`consecutive_obligations`, `consecutive_gap`). `<1>2` is a second, independently checked proof
of the asserted step: the cut rule requires its leaves although `QED` cites `<1>1` only.

**Genuine dependence.** Each continuation's obligation is the invalid `absent` obligation of
`NamedHave.Plain.Examples` plus exactly one fact: the unnamed formula (`Origin.had`) in the
first, the named formula (`Origin.namedHad 2 "h"`) in the second
(`consecutive_dependence`). Without it the leaf is refuted in Lean: `BY ONLY` in the first
(`onlyUnnamed_invalid`), no `USE` (`unused_invalid`), `USE` then `HIDE` (`hidden_invalid`) or
`USE` then `BY ONLY` (`usedOnly_invalid`) in the second. A labelled ordinary step in the
named block is not retained by plain `BY` either (`labelled_invalid`), and a `USE`d ordinary
step or module assumption is refused (`Error.selection`), not weakened.

**Nested cuts** (`nested`). The unnamed cut inside a step of the named cut's continuation:

```
<1>1. x < y => flag
  <2>h. HAVE x + 1 <= y /\ ~flag
  <2>1. x < y => flag
    <3> HAVE x + 1 <= y /\ ~flag
    <3> QED BY Gap!Upper, Width, Small
  <2> USE <2>h
  <2> QED BY Gap!Upper, Width, Small
<1> QED BY ONLY <1>1, Gap!Lower
```

The named formula is in scope at `<3> QED` but not usable (no citation, and the `USE` comes after
the step); the unnamed one is not in scope at `<2> QED`. The same evidence certifies it
(`nested_gap`). A `USE <2>h` before `<2>1` reaches its proof, as in tlapm. Because
`LeafPolicy.namedHad` reads plain `BY` in every scope with a named `HAVE` formula, it already
reads this nesting with the same obligations; the composed policy is needed when an unnamed
cut's plain continuation is outside every named `HAVE` block, as in `consecutive`.

`tests/semantics/tla-have-scope/check.py` prints pinned tlapm's obligations for a mirror of each
source here and compares the visible facts of every leaf with the selections below.
-/

namespace Silmaril.ProofFormats.TLA.Integer.MixedHave.Examples

open Silmaril.Logic.Temporal.TLA
open Smt.Integer Smt.Integer.Leaf DataElab DataElab.Tagged Resolution
open ProofFrontEnd (FactRef ProfiledProof)
open LeafScope (Origin Citation LeafPolicy)
open Integer.Steps.Examples (quoteResolved)
open Integer.Suffices.Examples (withProof)
open Integer.NamedHave.Plain.Examples (evidenceOf absentContinuation)

universe u

meta section

/-- Consecutive cuts: an unnamed `HAVE` in `<1>1`, a named one in `<1>2`. -/
public def consecutiveProof : String :=
  "<1>1. x < y => flag\n" ++
  "  <2> HAVE x + 1 <= y /\\ ~flag\n" ++
  "  <2> QED BY Gap!Upper, Width, Small\n" ++
  "<1>2. x < y => flag\n" ++
  "  <2>h. HAVE x + 1 <= y /\\ ~flag\n" ++
  "  <2> USE <2>h\n" ++
  "  <2> QED BY Gap!Upper, Width, Small\n" ++
  "<1> QED BY ONLY <1>1, Gap!Lower"

/-- `consecutiveProof` with `edits` applied, in `Gap`. -/
public def withConsecutive (edits : List (String × String)) : List (String × String) :=
  withProof consecutiveProof edits

/-- Nested cuts: an unnamed `HAVE` in a step of a named `HAVE`'s continuation. -/
public def nestedProof : String :=
  "<1>1. x < y => flag\n" ++
  "  <2>h. HAVE x + 1 <= y /\\ ~flag\n" ++
  "  <2>1. x < y => flag\n" ++
  "    <3> HAVE x + 1 <= y /\\ ~flag\n" ++
  "    <3> QED BY Gap!Upper, Width, Small\n" ++
  "  <2> USE <2>h\n" ++
  "  <2> QED BY Gap!Upper, Width, Small\n" ++
  "<1> QED BY ONLY <1>1, Gap!Lower"

public def withNested (edits : List (String × String)) : List (String × String) :=
  withProof nestedProof edits

end

set_option maxRecDepth 8192

/-- The composed policy. -/
@[expose] public def haves : LeafPolicy := LeafPolicy.or .had .namedHad

/-- The typed proof of a resolution under `policy`, with unnamed `HAVE` steps read exactly. -/
@[expose] public def mixedWith (policy : LeafPolicy) (r : Profile.ResolvedProof) :
    Except Profile.Error Steps.Proof :=
  Profile.toProofWith policy r (exactHave := true)

@[expose] public def refusal (policy : LeafPolicy) (r : Profile.ResolvedProof) :
    Option Profile.Error :=
  match mixedWith policy r with
  | .ok _ => none
  | .error e => some e

/-- Same obligations, so the same admission: a refutation of one leaf refutes the other. -/
public theorem admit_of_obligation {a b : Scoped} (same : a.obligation = b.obligation) :
    a.admit = b.admit := by
  simp only [Scoped.admit, same]

/-- A leaf with the `absent` obligation of `NamedHave.Plain.Examples` is invalid in every
policy: `d = 1, x = y = 0, flag = FALSE`. -/
public theorem invalid_of_absent {leaf : Scoped}
    (same : leaf.obligation = absentContinuation.obligation) (policy : Policy.{u}) :
    ¬ leaf.Valid policy :=
  Scoped.not_valid_of_assignment
    ((admit_of_obligation same).trans NamedHave.Plain.Examples.absent_admit)
    NamedHave.Plain.Examples.counter_sorted
    fun φ member => List.all_eq_true.mp NamedHave.Plain.Examples.counter_sat φ member

/-- The leaves of `ExactHave.Examples` whose obligations the mixed proofs repeat. -/
@[expose] public def exactJ : Scoped := ExactHave.Examples.justificationLeaf
@[expose] public def exactC : Scoped := ExactHave.Examples.continuationLeaf
@[expose] public def exactQ : Scoped := ExactHave.Examples.qedLeaf

/-- Evidence for a list drawn from those three leaves. -/
@[expose] public noncomputable def reused (leaves : List Scoped)
    (drawn : ∀ leaf ∈ leaves, leaf = exactJ ∨ leaf = exactC ∨ leaf = exactQ) :
    ∀ leaf ∈ leaves, Steps.ScopedEvidence leaf := fun leaf member =>
  ExactHave.Examples.evidence leaf (by
    rw [ExactHave.Examples.scoped_eq]
    rcases drawn leaf member with rfl | rfl | rfl <;> simp [exactJ, exactC, exactQ])

/-- Both mixed proofs draw their five leaves from those three. -/
public theorem drawn {a b c d e : Scoped} (ha : a = exactJ ∨ a = exactC ∨ a = exactQ)
    (hb : b = exactJ ∨ b = exactC ∨ b = exactQ) (hc : c = exactJ ∨ c = exactC ∨ c = exactQ)
    (hd : d = exactJ ∨ d = exactC ∨ d = exactQ) (he : e = exactJ ∨ e = exactC ∨ e = exactQ) :
    ∀ leaf ∈ [a, b, c, d, e], leaf = exactJ ∨ leaf = exactC ∨ leaf = exactQ := by
  intro leaf member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;> assumption

/-! ## Consecutive cuts -/

@[expose] public def consecutiveResolved : Profile.ResolvedProof :=
  by_elab (quoteResolved Integer.Leaf.Examples.source (withConsecutive []))

/-- The front end resolves the two plain leaves the same way under every reading: the unnamed
formula is reported usable at the first, `<2>h` (by the `USE`) at the second, and neither at
the other one's leaf. -/
example : (match consecutiveResolved.proof with
    | .step _ _ (.have unit _ _ _ _ (.leaf aStatus aUsable))
        (.step _ _ (.namedHave _ _ _ _ _ _ (.leaf bStatus bUsable)) _) =>
      some (aStatus == .byFacts false [.hypothesis "Upper", .assumption 1, .assumption 2] &&
        aUsable.contains (.had unit) && !aUsable.contains (.step ⟨2, "h"⟩) &&
        bStatus == .byFacts false [.hypothesis "Upper", .assumption 1, .assumption 2] &&
        bUsable.contains (.step ⟨2, "h"⟩) && !bUsable.contains (.had unit) &&
        !bUsable.contains (.step ⟨1, "1"⟩))
    | _ => none) = some true := by
  decide +kernel

@[expose] public def consecutive : Steps.Proof :=
  (mixedWith haves consecutiveResolved).toOption.get (by decide +kernel)

/-- `<1>1` is closed by the exact unnamed cut with a plain continuation, `<1>2` by the named cut
with `F` tagged `Origin.namedHad` and the `USE`d `<2>h` read as its citation. -/
example : (match consecutive.tree with
    | .step 1 "1" _ (.exactHave _ (.leaf [.antecedent])
        (.plain [.hypothesis "Gap" "Upper", .assumption "Width", .assumption "Small"]))
        (.step 1 "2" _ (.namedHad 2 "h" _ (.leaf [.step 2 "h"])
          (.plain [.hypothesis "Gap" "Upper", .assumption "Width", .assumption "Small",
            .namedHad 2 "h"]))
          (.leaf [.step 1 "1", .hypothesis "Gap" "Lower"])) => true
    | _ => false) = true := by
  decide +kernel

example : consecutive.scoped.length = 5 := by decide +kernel

@[expose] public def unnamedLeaf : Scoped := consecutive.scoped[1]'(by decide +kernel)
@[expose] public def namedLeaf : Scoped := consecutive.scoped[3]'(by decide +kernel)

/-- Beyond the theorem's context, each leaf's scope has only: the unnamed step's generated
sequent; its formula; `<1>1` and the named step's sequent; `<1>1` and its formula; `<1>1` and
`<1>2`. The unnamed formula never reaches the second block, and no `H` is a fact. -/
example : consecutive.scoped.map (fun leaf =>
    (leaf.statement.facts.drop consecutive.statement.facts.length).map (·.origin)) =
    [[.antecedent], [.had], [.step 1 "1", .step 2 "h"], [.step 1 "1", .namedHad 2 "h"],
      [.step 1 "1", .step 1 "2"]] := by
  decide +kernel

/-- The selections of the two plain leaves: the cited facts, the domains, and one `HAVE`
formula each. No uncited hypothesis (`Gap!Lower`, `Noise`, `x = y`), module assumption
(`Spare`) or step (`<1>1`) is kept. -/
public theorem consecutive_usable :
    unnamedLeaf.only = false ∧ namedLeaf.only = false ∧
    unnamedLeaf.usable.map (·.origin) =
      [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain, .domain,
        .hypothesis (some "Upper"), .had] ∧
    namedLeaf.usable.map (·.origin) =
      [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain, .domain,
        .hypothesis (some "Upper"), .namedHad 2 "h"] := by
  decide +kernel

/-- Each plain leaf's selection is the `absent` one plus exactly its own `HAVE` formula, so each
depends on a different cut. -/
public theorem consecutive_dependence :
    unnamedLeaf.usable.dropLast.map (·.term) = absentContinuation.usable.map (·.term) ∧
    namedLeaf.usable.dropLast.map (·.term) = absentContinuation.usable.map (·.term) ∧
    unnamedLeaf.statement.goal = absentContinuation.statement.goal ∧
    namedLeaf.statement.goal = absentContinuation.statement.goal := by
  refine ⟨?_, ?_, rfl, rfl⟩ <;> rfl

/-- The five leaves have the obligations of `ExactHave.Examples`' implicit proof, continuation,
implicit proof, continuation and `QED`. -/
public theorem consecutive_obligations :
    consecutive.scoped.map (·.obligation) =
      [exactJ, exactC, exactJ, exactC, exactQ].map (·.obligation) := by
  rfl

/-- The parsed mixed proof, certified by the transferred evidence. -/
public theorem consecutive_gap (policy : Policy.{u}) : consecutive.Valid policy :=
  Steps.Proof.valid_of_scopedEvidence
    (evidenceOf consecutive_obligations (reused _ (drawn (.inl rfl) (.inr (.inl rfl))
      (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl))))) policy

/-- The order of composition does not matter. -/
example : (mixedWith (LeafPolicy.or .namedHad .had) consecutiveResolved).toOption.map
    (·.scoped.map (·.obligation)) = some (consecutive.scoped.map (·.obligation)) := by
  rfl

/-- Every earlier policy refuses one of the two plain leaves: `byOnly`, `sufficient` and
`sequent` the first, `had` the second (the named formula is an ordinary step there, and the
`USE`d step is not retained), `namedHad` the first (no named formula in its scope). -/
example : [LeafPolicy.byOnly, .sufficient, .sequent, .had, .namedHad].all (fun policy =>
    refusal policy consecutiveResolved ==
      some (.status (.byFacts false [.hypothesis "Upper", .assumption 1, .assumption 2]))) := by
  decide +kernel

/-- Without `exactHave` the unnamed step keeps the stronger cut, whose implicit proof is
`ExactHave.Examples`' refuted `stronger` leaf. -/
example : (Profile.toProofWith haves consecutiveResolved).toOption.map
    (·.scoped.head?.map (·.obligation)) =
    some (some ExactHave.Examples.strongerJustification.obligation) := by
  rfl

/-! ### Removing either fact -/

/-- `BY ONLY Gap!Upper, Width, Small` in the unnamed block: `ONLY` drops the unnamed formula. -/
@[expose] public def onlyUnnamed : Steps.Proof :=
  (mixedWith haves (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withConsecutive [("  <2> QED BY Gap!Upper, Width, Small\n<1>2.",
      "  <2> QED BY ONLY Gap!Upper, Width, Small\n<1>2.")]))))
    |>.toOption.get (by decide +kernel)

public theorem onlyUnnamed_invalid (policy : Policy.{u}) :
    ¬ (onlyUnnamed.scoped[1]'(by decide +kernel)).Valid policy :=
  invalid_of_absent (by rfl) policy

/-- No `USE <2>h`: the named formula is in scope but hidden. -/
@[expose] public def unused : Steps.Proof :=
  (mixedWith haves (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withConsecutive [("  <2> USE <2>h\n", "")]))))
    |>.toOption.get (by decide +kernel)

example : (unused.scoped[3]?).map (fun leaf =>
    (leaf.statement.facts.any (·.origin == .namedHad 2 "h"),
      leaf.usable.any (·.origin == .namedHad 2 "h"))) = some (true, false) := by
  decide +kernel

public theorem unused_invalid (policy : Policy.{u}) :
    ¬ (unused.scoped[3]'(by decide +kernel)).Valid policy :=
  invalid_of_absent (by rfl) policy

/-- `USE <2>h` then `HIDE <2>h`: hidden again. -/
@[expose] public def hidden : Steps.Proof :=
  (mixedWith haves (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withConsecutive [("  <2> USE <2>h\n", "  <2> USE <2>h\n  <2> HIDE <2>h\n")]))))
    |>.toOption.get (by decide +kernel)

public theorem hidden_invalid (policy : Policy.{u}) :
    ¬ (hidden.scoped[3]'(by decide +kernel)).Valid policy :=
  invalid_of_absent (by rfl) policy

/-- Citing `<2>h` after the `HIDE` uses it again: the certified obligations. -/
example : (mixedWith haves (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withConsecutive [("  <2> USE <2>h\n  <2> QED BY Gap!Upper",
      "  <2> USE <2>h\n  <2> HIDE <2>h\n  <2> QED BY <2>h, Gap!Upper")])))).toOption.map
      (·.scoped.map (·.obligation)) = some (consecutive.scoped.map (·.obligation)) := by
  rfl

/-- `USE <2>h` then `BY ONLY Gap!Upper, Width, Small`: `ONLY` ignores the `USE`d fact. -/
@[expose] public def usedOnly : Steps.Proof :=
  (mixedWith haves (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withConsecutive [("  <2> USE <2>h\n  <2> QED BY ", "  <2> USE <2>h\n  <2> QED BY ONLY ")]))))
    |>.toOption.get (by decide +kernel)

public theorem usedOnly_invalid (policy : Policy.{u}) :
    ¬ (usedOnly.scoped[3]'(by decide +kernel)).Valid policy :=
  invalid_of_absent (by rfl) policy

/-! ### Ordinary facts are not retained -/

/-- A labelled ordinary step after the named `HAVE`, uncited: plain `BY` is read there (the named
formula is in scope) but neither the step nor the named formula is usable. -/
@[expose] public def labelled : Steps.Proof :=
  (mixedWith haves (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withConsecutive [("  <2> USE <2>h\n",
      "  <2>1. x + 1 <= y /\\ ~flag\n    BY <2>h\n")]))))
    |>.toOption.get (by decide +kernel)

example : (labelled.scoped[4]?).map (fun leaf =>
    (leaf.statement.facts.drop consecutive.statement.facts.length).map (·.origin)) =
    some [.step 1 "1", .namedHad 2 "h", .step 2 "1"] := by
  decide +kernel

public theorem labelled_invalid (policy : Policy.{u}) :
    ¬ (labelled.scoped[4]'(by decide +kernel)).Valid policy :=
  invalid_of_absent (by rfl) policy

/-- The same labelled step in the unnamed block, in place of the `HAVE`: no `HAVE` formula is in
the plain leaf's scope, so the composed policy does not read it. -/
example : refusal haves (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withConsecutive [("  <2> HAVE x + 1 <= y /\\ ~flag\n  <2> QED BY Gap!Upper",
      "  <2>1. x + 1 <= y /\\ ~flag\n    BY ONLY Gap!Lower\n  <2> QED BY Gap!Upper")]))) =
    some (.status (.byFacts false [.hypothesis "Upper", .assumption 1, .assumption 2])) := by
  decide +kernel

/-- A `USE`d ordinary step under plain `BY`: tlapm would use it; the policy does not retain it,
so the leaf is refused, not weakened. -/
example : refusal haves (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withConsecutive [("  <2> USE <2>h\n",
      "  <2>1. x + 1 <= y /\\ ~flag\n    BY <2>h\n  <2> USE <2>1\n")]))) =
    some .selection := by
  decide +kernel

/-- A `USE`d module assumption in the unnamed block, or a `USE`d earlier step in the named
block: refused likewise. -/
example : refusal haves (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withConsecutive [("  <2> QED BY Gap!Upper, Width, Small\n<1>2.",
      "  <2> USE Spare\n  <2> QED BY Gap!Upper, Width, Small\n<1>2.")]))) =
    some .selection := by
  decide +kernel

example : refusal haves (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withConsecutive [("  <2> USE <2>h\n", "  <2> USE <2>h, <1>1\n")]))) =
    some .selection := by
  decide +kernel

/-- A plain `<1> QED` is outside both blocks: no `HAVE` formula is in its scope. -/
example : refusal haves (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withConsecutive [("<1> QED BY ONLY <1>1,", "<1> QED BY <1>1,")]))) =
    some (.status (.byFacts false [.step ⟨1, "1"⟩, .hypothesis "Lower"])) := by
  decide +kernel

/-! ## Nested cuts -/

@[expose] public def nestedResolved : Profile.ResolvedProof :=
  by_elab (quoteResolved Integer.Leaf.Examples.source (withNested []))

@[expose] public def nested : Steps.Proof :=
  (mixedWith haves nestedResolved).toOption.get (by decide +kernel)

/-- The named cut's continuation contains `<2>1`, closed by the exact unnamed cut. -/
example : (match nested.tree with
    | .step 1 "1" _ (.namedHad 2 "h" _ (.leaf [.step 2 "h"])
        (.step 2 "1" _ (.exactHave _ (.leaf [.antecedent])
            (.plain [.hypothesis "Gap" "Upper", .assumption "Width", .assumption "Small"]))
          (.plain [.hypothesis "Gap" "Upper", .assumption "Width", .assumption "Small",
            .namedHad 2 "h"])))
        (.leaf _) => true
    | _ => false) = true := by
  decide +kernel

/-- The named formula is in scope at `<3> QED` but not usable there; the unnamed formula is not
in scope at `<2> QED`. -/
example : nested.scoped.map (fun leaf =>
    (leaf.statement.facts.drop nested.statement.facts.length).map (·.origin)) =
    [[.step 2 "h"], [.namedHad 2 "h", .antecedent], [.namedHad 2 "h", .had],
      [.namedHad 2 "h", .step 2 "1"], [.step 1 "1"]] ∧
    (nested.scoped[2]?).map (·.usable.any (·.origin == .namedHad 2 "h")) = some false := by
  decide +kernel

public theorem nested_obligations :
    nested.scoped.map (·.obligation) =
      [exactJ, exactJ, exactC, exactC, exactQ].map (·.obligation) := by
  rfl

public theorem nested_gap (policy : Policy.{u}) : nested.Valid policy :=
  Steps.Proof.valid_of_scopedEvidence
    (evidenceOf nested_obligations (reused _ (drawn (.inl rfl) (.inl rfl)
      (.inr (.inl rfl)) (.inr (.inl rfl)) (.inr (.inr rfl))))) policy

/-- `LeafPolicy.namedHad` already reads this nesting, with the same obligations: the plain leaf
of the unnamed cut is in the named formula's scope. `LeafPolicy.had` does not: the `USE`d `<2>h`
is an ordinary step under it. -/
example : (mixedWith .namedHad nestedResolved).toOption.map (·.scoped.map (·.obligation)) =
    some (nested.scoped.map (·.obligation)) ∧
    refusal .had nestedResolved ==
      some (.status (.byFacts false [.hypothesis "Upper", .assumption 1, .assumption 2])) := by
  refine ⟨rfl, ?_⟩
  decide +kernel

/-- `USE <2>h` before `<2>1` reaches the nested proof's plain leaf (as in tlapm): its selection
then has both formulas. -/
example : (mixedWith haves (by_elab (quoteResolved Integer.Leaf.Examples.source
    (withNested [("  <2> USE <2>h\n", ""),
      ("  <2>1. x < y => flag\n", "  <2> USE <2>h\n  <2>1. x < y => flag\n")])))).toOption.map
      (fun p => (p.scoped[2]?).map (·.usable.map (·.origin))) =
    some (some [.assumption (some "Width"), .assumption (some "Small"), .domain, .domain,
      .domain, .hypothesis (some "Upper"), .namedHad 2 "h", .had]) := by
  decide +kernel

end Silmaril.ProofFormats.TLA.Integer.MixedHave.Examples
