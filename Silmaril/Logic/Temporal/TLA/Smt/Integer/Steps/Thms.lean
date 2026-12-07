module

public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Defs
public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.Smt.Integer.Steps

/-! # The cut rule of a structured proof

`Tree.valid_of_leaves`: when every leaf of a proof of `s` is valid, `s` is. A step's formula
is used only by the leaves after it, and the leaves of the step's own proof are among those
that must be valid, so the rule never assumes a step because a later leaf names it. A
`SUFFICES F` step's formula is used only by its justification, and the leaves of the rest of
the block, which prove `F`, must be valid too (`Statement.valid_of_suffices`). A
`SUFFICES ASSUME H PROVE F` step's proof uses the conditional `H => F`, and the leaves of the
rest of the block prove `F` with `H` as a fact (`Statement.valid_of_sufficesSequent`): the cut
proves the conditional in every valuation of the context from the continuation's judgment,
because `H` is a Boolean there (`Steps.decides`).
`Proof.valid_of_evidence` reads the same rule with a `Leaf.Certificate`, accepted
integer lemmas and an accepted LRAT refutation for each leaf.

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

/-- The `SUFFICES ASSUME H PROVE F` cut: the goal under the context and the conditional
`H => F` (where `H` is decided; `assumingSequent`), and `F` under the context and `H`, give the
goal under the context. `H` is a fact of the continuation only, and the conditional is
discharged here from the continuation's judgment, not taken from source. -/
theorem Statement.valid_of_sufficesSequent {s : Statement} {premise conclusion : Term}
    (justification : (assumingSequent s premise conclusion).obligation.Valid policy)
    (continuation : (opening s premise conclusion).obligation.Valid policy) :
    s.obligation.Valid policy :=
  Proofs.Logic.Temporal.TLA.Smt.Integer.Steps.valid_of_sufficesSequent justification continuation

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
