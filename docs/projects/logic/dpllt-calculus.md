# Checked ground DPLL(T)

Import `Silmaril.Logic.Smt.DPLLT.Calculus.Thms`. The input is a finite
`AtomMap` and a list of typed clauses. `Derivation oracle F σ result` checks
a proof tree for the clauses `F` under the signed trail `σ`. A backtrack node
requires a refutation of the first polarity and continues at the same parent
with the opposite polarity. A clause added by `learn` is available in that
node's subtree. `TheoryOracle.valid_blockingClause` licenses the blocking
clause of a refuted theory core.

The theory interface consumes a trail and returns an optional UFLIA
institution certificate for `trailTheory σ`. A SAT leaf checks CNF evaluation
and trail agreement for a Boolean assignment realized by the returned model.
`Derivation.sound` gives the semantics of either outcome, and
`Derivation.unsat` and `Derivation.sat_model` expose the two conclusions.
`complete` and `unsat_iff` assume the theory oracle returns a certificate
on every total trail. The proof enumerates the indices with `List.finRange`.

## Executable reference search

Import `Silmaril.Logic.Smt.DPLLT.Calculus.Search.Thms`. In the
`Silmaril.Logic.Smt.DPLLT.Calculus.Search` namespace, `solve oracle F` returns
`Option (CheckedResult oracle F [])`. `none` means unknown. For an institution
consumer, `(solve oracle F).map toCertificate` returns the shared UFLIA
`Room.Certificate` for `problemTheory F`, the set of recomposed clauses.

The policy checks for a falsified clause, propagates the first Boolean unit in
clause and literal order, then splits on the least fresh atom, positive first.
The number of fresh indices from `List.finRange` strictly decreases on every
recursive call. A SAT result closes the search immediately. After a refuted
first branch, chronological backtracking tries the other polarity from the
parent trail. After an unknown first branch, the other polarity can still
return a SAT witness. Closing a split as UNSAT requires both branches refuted.

The policy queries `TheoryOracle` on total trails that survive Boolean
conflict checking. An UNSAT receipt licenses a `theoryConflict` for that
trail. A model receipt supplies a `model` derivation: on a total trail, any
clause false under the model's projected assignment would have already been
falsified by the trail. The projection is used in the erased proof, so the
executable search only evaluates Boolean syntax and consumes oracle receipts.
The calculus also verifies partial-trail theory propagation and learning.
The reference policy uses Boolean propagation and exact-trail theory conflicts.

`LiveLeaf F start leaf` describes the oracle-query leaves of the Boolean
search tree from `start`, taking both children at every split. Boolean
conflicts close their branch before an oracle query. The theorem
`LiveLeaf.total` shows that each such trail is total.

- `solve_sound` interprets every returned verdict via its calculus derivation.
- `solve_isSome` rules out unknown if every live leaf has either a checked
  model or a checked conflict. The calculus assumption `oracle.Complete`
  implies this hypothesis via `LiveLeaf.total`.
- `solve_unsat_iff` states that `IsUnsat (solve oracle F)` holds exactly when
  `oracle.Refutes leaf` holds for every `LiveLeaf F [] leaf`. This includes
  problems closed entirely by Boolean conflict. A refutation-only oracle can
  therefore give a checked UNSAT answer whenever it covers those leaves.

The decreasing measure bounds the outer search independently of the oracle.
An executable run requires an effective oracle implementation that returns
on its queries. An adapter can return `none` for a timeout, an unsupported
query or an answer with no checked receipt. Oracle coverage is a hypothesis
about certified answers on these trails. It makes no claim about an oracle
deciding arbitrary theories. The entry point accepts an already clausal
problem over a finite atom table.

## Typed UFLIA refutation oracle

Use `TheoryOracle.ofUfliaRefutations` with
`NelsonOppen.UfliaBridge.refutationChecker`. The caller supplies an optional
arrangement certificate function indexed by the assertions of each queried trail.
`Trail.toUflia` preserves the trail's order and duplicates. It uses the atom's
formula for a positive literal and applies built-in `not` for a negative one.
`Trail.holds_toUflia` equates satisfaction of that list with satisfaction of the
signed trail. The institution's `trailTheory` uses the same list.

Acceptance returns an UNSAT receipt for that exact query. Missing evidence or
a rejected check returns unknown. The adapter only supplies refutation
receipts. The theory oracle can be passed directly to the clausal search.
It also fits a caller that projects its search trail onto the original
theory atom table before consulting a `TheoryOracle`.
[Oracle adapter](../../../Silmaril/Logic/Smt/DPLLT/Calculus/Uflia/Thms.lean) ·
[Typed checker](../../../Silmaril/Logic/Smt/NelsonOppen/UfliaBridge/Refutation/Thms.lean)

The unit CNF asserting `f (0 + 0) < f 0` has one live theory query. The
regression proves that `Search.solve` returns UNSAT by checking the local
refutation evidence for each arrangement in Lean. The purified scope has six
integer variables and two Boolean variables, so the exhaustive checker can
enumerate up to 2⁴⁰ candidate matrices. The mixed regression proves
acceptance without running that enumeration. A reduced `false` unit CNF
exercises the executable checker with two Boolean variables and at most
16 matrices. The executable tests also cover absent evidence and a missing
component certificate.
[Regression](../../../Silmaril/Logic/Smt/DPLLT/Calculus/Uflia/Tests.lean)

Run the checked rule and executable outcome fixtures with

```sh
lake build --wfail +Silmaril.Logic.Smt.DPLLT.Calculus.Tests \
  +Silmaril.Logic.Smt.DPLLT.Calculus.Search.Tests \
  +Silmaril.Logic.Smt.DPLLT.Calculus.Uflia.Tests
```
