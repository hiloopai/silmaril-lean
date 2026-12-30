module

public import Silmaril.ProofFormats.TLA.Integer.MixedHave.Counterexample
public import Silmaril.ProofFormats.TLA.Integer.Steps.Examples
public meta import Silmaril.ProofFormats.TLA.Integer.ProofEdits
public meta import Silmaril.ProofFormats.TLA.Integer.Steps.Examples
import Silmaril.Logic.Temporal.TLA.LeafScope.Thms
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
public meta import Lean

/-! # Mixed `HAVE` fixtures and scope checks

Resolving the consecutive and nested cuts and checking which facts are usable needs no
`ExactHave` certificates. `MixedHave.Examples` transfers their evidence to these proofs. -/

namespace Silmaril.ProofFormats.TLA.Integer.MixedHave.Examples

open Silmaril.Logic.Temporal.TLA
open Smt.Integer Smt.Integer.Leaf DataElab DataElab.Tagged Resolution
open LeafScope (LeafPolicy)
open Integer.Steps.Examples (quoteResolved)
open Integer.Suffices.Examples (withProof)
open Integer.NamedHave.Plain.Examples (absentContinuation)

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
