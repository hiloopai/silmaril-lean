# Finite safety and return matching across an Example 18 peer fork

`Fork.Finite.adequacy` transfers safety and return observations along
finite schedules on the original physical pools. The caller can start at
literal aliased InitCall. Any number of disjoint ordinary peers may be
present, with at most one certified pending fork. The pending parent and
child are the existing finite no-fork store scripts. Their explicit split
and the policy refer to the current footprint list. The source safety
premise quantifies over every finite execution of the append-capable
`Fork.Step` relation, including executions that select the fork before the
caller or another live peer.
[Statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Fork/Finite/Thms.lean)
[Selected fork](pldi25-example18-peer-fork.md)

## Ordinary steps and source safety

`pending_step` inverts an actual nonselected target edge. The temporary
pool view replaces the pending slot with an empty returned thread. An
ordinary step at any other index commutes with that replacement and uses
the same shared state. The existing alias-aware matcher therefore proves
the updated caller phase, the ordinary peer certificates, and the
unselected byte and borrow-tree frame facts over the original union
footprint.

Every source step used by the ordinary matcher replays on the actual
source pool at the same physical index and with the same state change. An
ordinary run in the temporary view cannot select the returned slot, so the
replay keeps the pending source expression. The target step keeps the
pending target expression at that same index. The matcher reestablishes
write permits for the union, and the same disjoint split and script
certificates apply. This covers the literal entry prefix, the aliased
Reserved and activation phases, and the later phases through return.

For a masked safety query, the proof replays the whole queried finite
prefix on the actual source pool before applying the hypothesis. The
admitted source continuation grammar is closed under the ordinary steps
and excludes a fork at the evaluation focus. Therefore a dynamic step
witness supplied by safety at that queried ordinary slot has an empty
spawn list and gives an ordinary readiness witness. The literal entry
comes with its own certified steps and needs no post-entry grammar
premise. A separate focus inversion rules out an additional spawn edge at
an expression with an enabled ordinary step.

## Fork, finite prefixes, and observations

`match_step` consumes the pending certificate when the fork is selected.
It invokes the paired physical fork, takes one source selection at the
same index, and hands off to the ordinary relation with the updated
policy. The child starts at the old pool length on both sides. Ordinary
matches can stutter with strict decrease of the existing selected rank,
and they leave the footprint list fixed.

`match_steps` inducts over all finite target schedules. It concatenates
the matched source steps on the actual pools and transports source safety
to each matched endpoint by prefix concatenation. Each target selection
contributes a consecutive block of source selections at that same
index. At a related endpoint a target return has a source return at its
physical index, including an appended index. The caller observation
includes the published byte and erased call token. Peer returns observe
their empty result.

The concrete run keeps a fork pending through literal aliased entry and
both reductions of the empty-body call to `f`. The old peer at slot 2
stores to block 3 before the fork at slot 1. The appended child at slot 3
immediately stores to block 4. The parent stores to block 2. Both original
peers and the new child return at their physical indices. Lean checks the
actual target and source traces and applies the finite matching theorem
to the target trace under the dynamic source safety premise.
[Checked client](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Checks.lean)

## Boundary and frozen anchors

The fixed-slot scheduler's fairness proof still needs a growing-pool
round argument. That argument must align the source and target active
sets at the matched round boundaries, including children born inside a
round, and discharge omitted active selections using rank and readiness
transport across intervening steps. The result here is finite and assumes
actual source safety. The related program tables keep the existing
straight-line callee language. Repeated or nested forks, read-enabled
callees, Iris state interpretation, and contextual refinement are outside
this theorem.

In `coq_artifact.zip` (SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`),
`simulation/language.v:506–521` defines physical selection and append,
`simulation/adequacy.v:42–75,112–155,191–231` gives the safety,
step, and observation structure, and `simulation/closed_sim.v:41–54,235–248`
governs stutter and child pairing. `simulation/fairness.v:202–207`
gives coverage from the start of each round. The exact fork rule is
`tree_borrows/expr_semantics.v:476–477`. The literal caller is in
`tree_borrows/examples/protected/mutable_reorder_write_up_activated_paper.v:9–48,59–113`.
These paths are under `coq_artifact/simuliris/theories`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)
