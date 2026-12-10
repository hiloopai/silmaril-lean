# Finite families of Example 18 peer forks

`Fork.Family.match_birth` matches a selected peer fork with one actual
source fork at the same physical index. `Fork.Family.adequacy` lifts
finite safety and return matching to the resulting growing pools,
under source safety over every actual finite source execution.
The runtime remains `Fork.Step` and the traces remain `Fork.Finite.Steps`.
[Statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Fork/Family/Thms.lean)
[One-fork finite simulation](pldi25-example18-finite-fork.md)

## Certificates and append

A finite list associates one optional fork certificate with each peer
footprint. List index `j` is physical slot `j + 1`. A certificate gives
the exact parent and child expressions in the two programs, paired
no-fork store scripts for those expressions, and an explicit split of
the old union footprint into block-disjoint portions. The existing
policy checks disjointness from all other peer blocks, the main's
protected blocks, and its admitted callee writes. A pending slot's
union carries ordinary write permits in both real states.

At a selected fork the proof exposes just that slot to the checked
one-fork matcher. The other pending slots have returned placeholders
in the matcher's temporary view. Replacement then append commutes with
the same view after clearing the selected certificate and appending
an ordinary certificate cell. The physical reduction therefore updates
the parent and places the checked child at the old pool length on both
sides. It preserves both shared states and every other old thread
lookup, including the aliased main and already born children. Every
other pending certificate retains its code, split, and index. The new
block policy is the checked footprint split from the one-fork lemma.
The parent and child frames come from the actual matched edge.

## Ordinary selections and finite adequacy

For a nonpending selection, the ordinary alias-aware matcher sees
returned placeholders at all pending indices. A running slot in
that view is visible at the same index in the original pool. The proof
replays every ordinary source step with its exact state change on the
original pool. Thus queries to source safety apply after real reachable
prefixes, even when pending forks remain live. The source continuation
grammar excludes a spawn at the queried ordinary index. On the target,
checked ordinary readiness excludes a competing fork focus. Source
replay omits all pending indices, and the ordinary matcher reestablishes
their union permits and all other frames, including the caller phase.
The original fork expressions and certificates survive.

`match_steps` inducts over arbitrary finite schedules, extending
reachable source safety along the matched source run. It preserves the
sum of physical pool length and remaining certificates. Ordinary edges
keep both counts. Each fork consumes exactly one certificate, and
children have none. Hence the number of new slots is bounded by the
initial family. Returns at the main, original peers, and appended
children are matched at their actual indices.

## Checked orders and fairness boundary

The checked aliased InitCall fixture starts with pending parents at
slots 1 and 2. The first plan splits blocks 2 and 4. The second assigns
block 3 to its child and has an empty parent footprint. The actual
schedules `[1, 3, 2]` and `[2, 3, 1]` take both possible birth orders.
The first child writes at slot 3 before the other parent forks.
The second child lands at slot 4 in either order. Both traces preserve
the root and old alias tree on block 1, and their extensions match both
child returns under actual source safety.
[Checked client](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Checks.lean)

The existing `Fork.Fair.match_rounds` uses the at-most-one-pending
relation. Its hypotheses include actual reachable source safety and
an infinite target run whose rounds cover the active slots at their
start. This family result uses its checked old-index lookup lemma and
proves finite adequacy. Family fair-round transfer would need the
reblocking interface instantiated with the family relation and
old-slot rank transport across every matched birth. Nested forks,
unbounded spawning, read-enabled callees, and contextual refinement
are outside this result.
[One-fork fairness](pldi25-example18-fork-fair-rounds.md)

## Frozen anchors

The archive `coq_artifact.zip` has SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
Under `coq_artifact/simuliris/theories`,
`simulation/language.v:506–521` defines indexed replacement and ordered
append, and `tree_borrows/expr_semantics.v:476–477` gives the literal
fork head. `simulation/closed_sim.v:41–54,235–248` pairs children in the
positive source step. `simulation/adequacy.v:112–155,191–231` supplies
the simulation and safety pattern, and `simulation/fairness.v:127–162,202–207`
specifies old-slot activity and start-of-round coverage.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)
