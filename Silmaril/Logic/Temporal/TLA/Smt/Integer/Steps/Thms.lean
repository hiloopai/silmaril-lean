module

public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Defs
public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.Smt.Integer.Steps

/-! # The cut rule of a structured proof

`Tree.valid_of_leaves`: when every leaf of a proof of `s` is valid, `s` is. A step's formula is used
only by the leaves after it, and the leaves of the step's own proof are among those that must be
valid, so the rule never assumes a step because a later leaf names it. A `SUFFICES F` step's formula
is used only by its justification, and the leaves of the rest of the block, which prove `F`, must be
valid too (`Statement.valid_of_suffices`); a named `SUFFICES F` is the same cut with another origin
for `F` (`namedAssuming_obligation`, `Statement.valid_of_namedSuffices`). A `SUFFICES ASSUME H PROVE
F` step's proof uses the conditional `H => F`, and the leaves of the rest of the block prove `F`
with `H` as a fact (`Statement.valid_of_sufficesSequent`): the cut proves the conditional in every
valuation of the context from the continuation's judgment, because `H` is a Boolean there
(`Steps.decides`). Both are instances of the list cut for `SUFFICES ASSUME H₁, …, Hₖ PROVE F`
(`Statement.valid_of_sequentCut`), whose justification uses the conditional `H₁ => … => Hₖ => F` and
whose continuation may open any facts that hold wherever all the assumptions do: each assumption its
own fact (`components_opens`, `Statement.valid_of_componentsCut`; the unnamed step at `[H]`,
`assumingSequent_eq_assumingSequents`, `opening_eq_openingWith`) or their conjunction
(`combined_opens`, `Statement.valid_of_combinedCut`). An unnamed `SUFFICES ASSUME H₁, …, Hₖ PROVE
F` is the components instance (`Statement.valid_of_sufficesComponents`), and with one assumption
its leaves are the one-assumption step's (`Tree.sufficesComponents_singleton`). A named
`SUFFICES ASSUME H₁, …, Hₖ PROVE F` is the combined instance, with the conjunction behind the
step's name (`Statement.valid_of_namedSufficesSequent`); with one assumption its obligations are
the unnamed step's (`namedAssumingSequent_obligation`, `namedOpening_obligation`). A named
`CASE P` step's proof proves the goal `G` with `P` as a fact, and the later leaves use the branch
`P => G` (`Statement.valid_of_caseOf`): the cut proves the branch in every valuation of the context
from the step's proof. Exhaustiveness is never assumed: a leaf that proves `G` from the branches
proves it.
An unnamed `HAVE F` on the goal `H => G` has an implicit proof of `F` from `H`, and the rest of the
block proves `G` with `F` as a fact (`Statement.valid_of_have`): the cut proves `H => G` from both,
because `H` is a Boolean there. A named `HAVE F` has the reference's exact obligations: its implicit
proof proves `H => G` with the sequent `F => G` as a fact, and the rest of the block proves `G` with
`F` as a fact. Up to the facts' origins these are the two parts of the `SUFFICES ASSUME F PROVE G`
cut (`sequencing_obligation`, `naming_obligation`), whose rule proves the step
(`Statement.valid_of_namedHave`). An unnamed `HAVE F` read exactly has the same two parts with the
generated `.antecedent` origin for the sequent and the `.had` origin for `F`
(`Statement.valid_of_exactHave`); both are instances of the origin-parametrised cut
(`haveSequent_obligation`, `haveContinuation_obligation`, `Statement.valid_of_haveCut`), as is a
named `HAVE F` whose `F` a plain-`BY` policy tags `.namedHad` (`namedHaving_obligation`,
`Statement.valid_of_namedHad`). `Proof.valid_of_evidence` reads the same rule with a
`Leaf.Certificate`, accepted integer lemmas and an accepted LRAT refutation for each leaf.

`Tree.valid_of_scoped` is the same rule over `Tree.scoped`, whose leaves keep their own
selection, so a plain `BY` leaf is proved from exactly its usable facts.
`Proof.valid_of_scopedEvidence` reads it with a `Leaf.Scoped.Certificate` for each leaf.
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps

open DataElab.Tagged
open Leaf (Statement ByOnly Scoped Certificate)

universe u

variable {policy : Policy.{u}}

/-- The `SUFFICES F` cut: the goal under the context and `F`, and `F` under the context,
give the goal under the context. -/
theorem Statement.valid_of_suffices {s : Statement} {formula : Term}
    (justification : (assuming s formula).obligation.Valid policy)
    (continuation : (asserting s formula).obligation.Valid policy) : s.obligation.Valid policy :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.valid_of_suffices justification continuation

/-- The justification of the named `SUFFICES F` step `<level>label` has the obligation of the
unnamed step's justification: only the origin of `F` differs. -/
theorem namedAssuming_obligation {s : Statement} {level : Nat} {label : String}
    {formula : Term} :
    (namedAssuming s level label formula).obligation = (assuming s formula).obligation :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.namedAssuming_obligation

/-- The named `SUFFICES F` cut: the unnamed `SUFFICES F` cut, with `F` tagged
`.namedSufficient level label` in the justification. `F` is still never assumed: the rest of
the block must prove it. -/
theorem Statement.valid_of_namedSuffices {s : Statement} {level : Nat} {label : String}
    {formula : Term}
    (justification : (namedAssuming s level label formula).obligation.Valid policy)
    (continuation : (asserting s formula).obligation.Valid policy) : s.obligation.Valid policy :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.valid_of_namedSuffices justification continuation

/-- The `SUFFICES ASSUME H₁, …, Hₖ PROVE F` cut, for any further facts `opened` of the rest of
the block that hold wherever all the assumptions do: the goal under the context and the
conditional `H₁ => … => Hₖ => F` (where every `Hᵢ` is decided; `assumingSequents`), and `F`
under the context and `opened` (`openingWith`), give the goal under the context. The
conditional is discharged here from the continuation's judgment, not taken from source, and no
assumption is a fact of the justification. -/
theorem Statement.valid_of_sequentCut {origin : LeafScope.Origin} {s : Statement}
    {premises : List Term} {conclusion : Term} {opened : List Leaf.Fact}
    (opens : ∀ v, (∀ p ∈ premises, Holds policy v p) → ∀ f ∈ opened, Holds policy v f.term)
    (justification : (assumingSequents origin s premises conclusion).obligation.Valid policy)
    (continuation : (openingWith s opened conclusion).obligation.Valid policy) :
    s.obligation.Valid policy :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.valid_of_sequentCut opens justification
    continuation

/-- Each assumption, as its own fact, holds wherever all of them do. -/
theorem components_opens {origin : LeafScope.Origin} {premises : List Term}
    (v : DataElab.Valuation Data.Tagged.Value.{u}) (all : ∀ p ∈ premises, Holds policy v p) :
    ∀ f ∈ components origin premises, Holds policy v f.term :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.components_opens v all

/-- The conjunction of the assumptions, as one fact, holds wherever all of them do; no
assumption need be decided. -/
theorem combined_opens {origin : LeafScope.Origin} {premises : List Term}
    (v : DataElab.Valuation Data.Tagged.Value.{u}) (all : ∀ p ∈ premises, Holds policy v p) :
    ∀ f ∈ combined origin premises, Holds policy v f.term :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.combined_opens v all

/-- The list cut with each assumption its own fact in the rest of the block, as tlapm makes the
assumptions of an unnamed step visible. -/
theorem Statement.valid_of_componentsCut {origin tag : LeafScope.Origin} {s : Statement}
    {premises : List Term} {conclusion : Term}
    (justification : (assumingSequents origin s premises conclusion).obligation.Valid policy)
    (continuation :
      (openingWith s (components tag premises) conclusion).obligation.Valid policy) :
    s.obligation.Valid policy :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.valid_of_componentsCut justification continuation

/-- The list cut with the conjunction of the assumptions as one fact in the rest of the block,
as tlapm defines a named step's label there. -/
theorem Statement.valid_of_combinedCut {origin tag : LeafScope.Origin} {s : Statement}
    {premises : List Term} {conclusion : Term}
    (justification : (assumingSequents origin s premises conclusion).obligation.Valid policy)
    (continuation :
      (openingWith s (combined tag premises) conclusion).obligation.Valid policy) :
    s.obligation.Valid policy :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.valid_of_combinedCut justification continuation

/-- The obligation of a `SUFFICES ASSUME` step's proof does not depend on the conditional's
origin. -/
theorem assumingSequents_obligation {origin other : LeafScope.Origin} {s : Statement}
    {premises : List Term} {conclusion : Term} :
    (assumingSequents origin s premises conclusion).obligation =
      (assumingSequents other s premises conclusion).obligation :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.assumingSequents_obligation

/-- The proof of the one-assumption step is the list form at `[H]`. -/
theorem assumingSequent_eq_assumingSequents {s : Statement} {premise conclusion : Term} :
    assumingSequent s premise conclusion = assumingSequents .sufficient s [premise] conclusion :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.assumingSequent_eq_assumingSequents

/-- The rest of the block after the one-assumption step is the list form at `[H]`, with `H` its
own `.assumed` fact. -/
theorem opening_eq_openingWith {s : Statement} {premise conclusion : Term} :
    opening s premise conclusion = openingWith s (components .assumed [premise]) conclusion :=
  rfl

/-- The `SUFFICES ASSUME H PROVE F` cut: the goal under the context and the conditional
`H => F` (where `H` is decided; `assumingSequent`), and `F` under the context and `H`, give the
goal under the context. `H` is a fact of the continuation only, and the conditional is
discharged here from the continuation's judgment, not taken from source. It is the list cut at
`[H]`. -/
theorem Statement.valid_of_sufficesSequent {s : Statement} {premise conclusion : Term}
    (justification : (assumingSequent s premise conclusion).obligation.Valid policy)
    (continuation : (opening s premise conclusion).obligation.Valid policy) :
    s.obligation.Valid policy :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.valid_of_sufficesSequent justification continuation

/-- The unnamed `SUFFICES ASSUME H₁, …, Hₖ PROVE F` cut: the goal under the context and the
conditional `H₁ => … => Hₖ => F` (where every `Hᵢ` is decided; `assumingComponents`), and `F`
under the context and each `Hᵢ` as its own `.assumed` fact (`openingComponents`), give the goal
under the context. It is the components instance of the list cut
(`Statement.valid_of_componentsCut`); no `Hᵢ` is a fact of the justification. -/
theorem Statement.valid_of_sufficesComponents {s : Statement} {premises : List Term}
    {conclusion : Term}
    (justification : (assumingComponents s premises conclusion).obligation.Valid policy)
    (continuation : (openingComponents s premises conclusion).obligation.Valid policy) :
    s.obligation.Valid policy :=
  Statement.valid_of_componentsCut justification continuation

/-- With one assumption the unnamed components step has exactly the leaves of the one-assumption
step (`Tree.sufficesSequent`), whose front-end key (`FactRef.assumed`) and exact checker are
unchanged: the list reading is conservative over it. -/
theorem Tree.sufficesComponents_singleton {s : Statement} {premise conclusion : Term}
    {justification rest : Tree} :
    (Tree.sufficesComponents [premise] conclusion justification rest).leaves s =
        (Tree.sufficesSequent premise conclusion justification rest).leaves s ∧
      (Tree.sufficesComponents [premise] conclusion justification rest).scoped s =
        (Tree.sufficesSequent premise conclusion justification rest).scoped s :=
  ⟨Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.sufficesComponents_singleton_leaves,
    Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.sufficesComponents_singleton_scoped⟩

/-- The justification of the named `SUFFICES ASSUME H PROVE F` step `<level>label` with one
assumption has the obligation of the unnamed step's justification: only the origin of the
conditional differs. -/
theorem namedAssumingSequent_obligation {s : Statement} {level : Nat} {label : String}
    {premise conclusion : Term} :
    (namedAssumingSequent s level label [premise] conclusion).obligation =
      (assumingSequent s premise conclusion).obligation :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.namedAssumingSequent_obligation

/-- The rest of the block after the named `SUFFICES ASSUME H PROVE F` step `<level>label` with
one assumption has the obligation of the rest of the block after the unnamed step: the
conjunction of `[H]` is `H`, and only its origin differs. -/
theorem namedOpening_obligation {s : Statement} {level : Nat} {label : String}
    {premise conclusion : Term} :
    (namedOpening s level label [premise] conclusion).obligation =
      (opening s premise conclusion).obligation :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.namedOpening_obligation

/-- The named `SUFFICES ASSUME H₁, …, Hₖ PROVE F` cut: the list cut, with the conditional tagged
`.namedSufficient level label` in the justification and the conjunction of the assumptions
tagged `.step level label` in the rest of the block (`Statement.valid_of_combinedCut`). The
conditional is still discharged from the continuation's judgment. -/
theorem Statement.valid_of_namedSufficesSequent {s : Statement} {level : Nat} {label : String}
    {premises : List Term} {conclusion : Term}
    (justification : (namedAssumingSequent s level label premises conclusion).obligation.Valid
      policy)
    (continuation : (namedOpening s level label premises conclusion).obligation.Valid policy) :
    s.obligation.Valid policy :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.valid_of_namedSufficesSequent justification
    continuation

/-- The named `CASE P` cut: `G` under the context and `P`, and `G` under the context and the
branch `P => G` (where `P` is decided; `branching`), give `G` under the context. The branch is
discharged here from the step's proof, not taken from source, and no branch says the cases
are exhaustive. -/
theorem Statement.valid_of_caseOf {s : Statement} {level : Nat} {label : String}
    {condition : Term}
    (proof : (supposing s level label condition).obligation.Valid policy)
    (rest : (branching s level label condition).obligation.Valid policy) :
    s.obligation.Valid policy :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.valid_of_caseOf proof rest

/-- The unnamed `HAVE F` cut on the goal `H => G`: `F` under the context and `H`
(`justifying`), and `G` under the context and `F` (`having`), give `H => G` under the context.
The implication is derived here, where `H` is decided (`implication`), not taken from source,
and `F` is a fact of the continuation only. -/
theorem Statement.valid_of_have {s : Statement} {fact : Term}
    (justification : (justifying s fact).obligation.Valid policy)
    (continuation : (having s fact).obligation.Valid policy) :
    s.obligation.Valid policy :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.valid_of_have justification continuation

/-- The implicit proof of `HAVE F` on the goal `H => G`, read exactly, has the obligation of the
proof of `SUFFICES ASSUME F PROVE G`, whatever the origin of the sequent. -/
theorem haveSequent_obligation {s : Statement} {origin : LeafScope.Origin}
    {fact conclusion : Term} (h : consequent s = some conclusion) :
    (haveSequent origin s fact).obligation = (assumingSequent s fact conclusion).obligation :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.haveSequent_obligation h

/-- The rest of the block after `HAVE F` on the goal `H => G`, read exactly, has the
obligation of the rest of the block after `SUFFICES ASSUME F PROVE G`, whatever the origin of
`F`. -/
theorem haveContinuation_obligation {s : Statement} {origin : LeafScope.Origin}
    {fact conclusion : Term} (h : consequent s = some conclusion) :
    (haveContinuation origin s fact).obligation = (opening s fact conclusion).obligation :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.haveContinuation_obligation h

/-- The exact `HAVE F` cut on the goal `H => G`, for any origins: `H => G` under the context and
the sequent `F => G` (where `F` is decided; `haveSequent`), and `G` under the context and `F`
(`haveContinuation`), give `H => G` under the context. This is
`Statement.valid_of_sufficesSequent` for `SUFFICES ASSUME F PROVE G`; `H` need not be
decided. -/
theorem Statement.valid_of_haveCut {s : Statement} {sequent continued : LeafScope.Origin}
    {fact : Term}
    (justification : (haveSequent sequent s fact).obligation.Valid policy)
    (continuation : (haveContinuation continued s fact).obligation.Valid policy) :
    s.obligation.Valid policy :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.valid_of_haveCut justification continuation

/-- The implicit proof of a named `HAVE F` on the goal `H => G` has the obligation of the proof
of `SUFFICES ASSUME F PROVE G`; only the sequent's origin differs. -/
theorem sequencing_obligation {s : Statement} {level : Nat} {label : String}
    {fact conclusion : Term} (h : consequent s = some conclusion) :
    (sequencing s level label fact).obligation =
      (assumingSequent s fact conclusion).obligation :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.sequencing_obligation h

/-- The rest of the block after a named `HAVE F` on the goal `H => G` has the obligation of the
rest of the block after `SUFFICES ASSUME F PROVE G`; only the origin of `F` differs. -/
theorem naming_obligation {s : Statement} {level : Nat} {label : String}
    {fact conclusion : Term} (h : consequent s = some conclusion) :
    (naming s level label fact).obligation = (opening s fact conclusion).obligation :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.naming_obligation h

/-- The named `HAVE F` cut on the goal `H => G`: `H => G` under the context and the sequent
`F => G` (where `F` is decided; `sequencing`), and `G` under the context and `F` (`naming`),
give `H => G` under the context. This is `Statement.valid_of_sufficesSequent` for
`SUFFICES ASSUME F PROVE G`: the sequent is discharged from the continuation's judgment, not
taken from source, and `H` need not be decided. -/
theorem Statement.valid_of_namedHave {s : Statement} {level : Nat} {label : String}
    {fact : Term}
    (justification : (sequencing s level label fact).obligation.Valid policy)
    (continuation : (naming s level label fact).obligation.Valid policy) :
    s.obligation.Valid policy :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.valid_of_namedHave justification continuation

/-- The rest of the block after a named `HAVE F` whose `F` is tagged `.namedHad` for a
plain-`BY` policy has the same obligation as with `.step`: the tag changes which policy reads
the leaves, not what they must prove. -/
theorem namedHaving_obligation {s : Statement} {level : Nat} {label : String} {fact : Term} :
    (namedHaving s level label fact).obligation = (naming s level label fact).obligation :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.namedHaving_obligation

/-- The named `HAVE F` cut with `F` tagged `.namedHad` (`namedHaving`): the same rule as
`Statement.valid_of_namedHave`, an instance of `Statement.valid_of_haveCut`. -/
theorem Statement.valid_of_namedHad {s : Statement} {level : Nat} {label : String}
    {fact : Term}
    (justification : (sequencing s level label fact).obligation.Valid policy)
    (continuation : (namedHaving s level label fact).obligation.Valid policy) :
    s.obligation.Valid policy :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.valid_of_namedHad justification continuation

/-- The exact unnamed `HAVE F` cut on the goal `H => G`: `H => G` under the context and the
sequent `F => G`, named only by the generated citation (where `F` is decided;
`exactJustifying`), and `G` under the context and `F` as an `.had` fact (`exactHaving`), give
`H => G` under the context. `H` is a fact of neither part and need not be decided. -/
theorem Statement.valid_of_exactHave {s : Statement} {fact : Term}
    (justification : (exactJustifying s fact).obligation.Valid policy)
    (continuation : (exactHaving s fact).obligation.Valid policy) :
    s.obligation.Valid policy :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.valid_of_exactHave justification continuation

/-- Where the step is read, the current goal is `H => G` and `H` is decided. -/
theorem implication_some {s : Statement} {premise conclusion : Term}
    (h : implication s = some (premise, conclusion)) :
    s.goal = conditional premise conclusion ∧ decides s premise = true :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.implication_some h

/-- Disjunction elimination over two `CASE` conditions, with separate branch and closing
obligations: `G` under the context and `P`, `G` under the context and `Q`, and `P \/ Q` under
the context (the closing obligation, which is where the cases are shown to be exhaustive)
give `G`. Both conditions must be decided over the context (`decides`): in the tagged
semantics `P \/ Q` says nothing about `P` and `Q` when they are not Booleans. The parsed
client reads `CASE` through `valid_of_caseOf` instead, where the closing leaf proves `G` from
the branches; this rule states the same decomposition with an explicit exhaustiveness
obligation. -/
theorem Statement.valid_of_cases {s : Statement} {first second : Term}
    {firstLevel secondLevel : Nat} {firstLabel secondLabel : String}
    (decidedFirst : decides s first = true) (decidedSecond : decides s second = true)
    (firstCase : (supposing s firstLevel firstLabel first).obligation.Valid policy)
    (secondCase : (supposing s secondLevel secondLabel second).obligation.Valid policy)
    (exhaustive : (asserting s (.logic .or first second)).obligation.Valid policy) :
    s.obligation.Valid policy :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.valid_of_cases decidedFirst decidedSecond
    firstCase secondCase exhaustive

/-- Valid leaves prove the statement. -/
theorem Tree.valid_of_leaves {tree : Tree} {s : Statement}
    (valid : ∀ leaf ∈ tree.leaves s, leaf.Valid policy) : s.obligation.Valid policy :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.valid_of_leaves tree s valid

/-- Valid leaves prove the theorem. -/
theorem Proof.valid_of_leaves {p : Proof} (valid : ∀ leaf ∈ p.leaves, leaf.Valid policy) :
    p.Valid policy :=
  Tree.valid_of_leaves valid

/-- Evidence for one leaf: certificates bound to its obligation, accepted integer lemmas and
an accepted LRAT refutation of the exact strengthened CNF. -/
structure Evidence (leaf : ByOnly) where
  certificate : Certificate leaf
  weights : ∀ C ∈ certificate.input.lemmas,
    ∃ e, Smt.DPLLT.Arith.checkClause leafKey _ C e = true
  refutation : List Silmaril.Logic.SAT.LRAT.Step
  refutes : Silmaril.Logic.SAT.LRAT.check certificate.input.cnf refutation = true

/-- Evidence for every leaf of a proof proves the theorem, in every policy. -/
theorem Proof.valid_of_evidence {p : Proof} (evidence : ∀ leaf ∈ p.leaves, Evidence leaf)
    (policy : Policy.{u}) : p.Valid policy :=
  Proof.valid_of_leaves fun leaf member =>
    let e := evidence leaf member
    e.certificate.valid_of_lrat e.weights e.refutation e.refutes policy

/-! ### Leaves with their own selection -/

/-- Valid leaves, each with its own selection, prove the statement. -/
theorem Tree.valid_of_scoped {tree : Tree} {s : Statement}
    (valid : ∀ leaf ∈ tree.scoped s, leaf.Valid policy) : s.obligation.Valid policy :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.valid_of_scoped tree s valid

/-- Valid leaves, each with its own selection, prove the theorem. -/
theorem Proof.valid_of_scoped {p : Proof} (valid : ∀ leaf ∈ p.scoped, leaf.Valid policy) :
    p.Valid policy :=
  Tree.valid_of_scoped valid

/-- Evidence for one leaf with its own selection: certificates bound to its obligation,
accepted integer lemmas and an accepted LRAT refutation of the exact strengthened CNF. -/
structure ScopedEvidence (leaf : Scoped) where
  certificate : Scoped.Certificate leaf
  weights : ∀ C ∈ certificate.input.lemmas,
    ∃ e, Smt.DPLLT.Arith.checkClause leafKey _ C e = true
  refutation : List Silmaril.Logic.SAT.LRAT.Step
  refutes : Silmaril.Logic.SAT.LRAT.check certificate.input.cnf refutation = true

/-- Evidence for every leaf of a proof, each with its own selection, proves the theorem, in
every policy. -/
theorem Proof.valid_of_scopedEvidence {p : Proof}
    (evidence : ∀ leaf ∈ p.scoped, ScopedEvidence leaf) (policy : Policy.{u}) : p.Valid policy :=
  Proof.valid_of_scoped fun leaf member =>
    let e := evidence leaf member
    e.certificate.valid_of_lrat e.weights e.refutation e.refutes policy

end Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps
