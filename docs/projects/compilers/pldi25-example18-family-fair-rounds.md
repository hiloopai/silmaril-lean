# Fair-round matching for finite Example 18 fork families

`Fork.Family.match_rounds` transfers fair rounds on the actual growing
pools. It requires `Fork.Family.Related`, the current disjoint footprint
policy, reachable source safety over `Fork.Finite.Steps`, and an actual
infinite target run whose rounds cover the active slots at their start.
The resulting source run is fair. Each source round matches a nonempty
contiguous interval of target rounds, at the original physical indices.
The endpoints carry the current family relation and footprint policy.
[Family fair-round statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Fork/Family/Fair/Thms.lean)
[Finite family safety and returns](pldi25-example18-fork-family.md)

## Matched steps and finite births

The selected-step proof uses the existing `Fork.Step` relation and the
certified family's actual matching edges. A selected birth takes
exactly one source fork and spends one certificate. A zero-source
match is therefore an ordinary step with an empty spawn list and a
strict decrease at the selected target slot. For a different old
index, physical replacement and append preserve its lookup, hence its
expression rank. These facts are composed along the actual prefix.
They compare ranks only for slots present before the prefix. A newly
appended slot starts with the rank of its own expression.
[Ranked step and certificate statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Fork/Family/Thms.lean)

The sum of pool length and remaining certificates is constant at
every matched boundary. Every birth already has its corresponding
source selection, and the initial certificate count bounds the total
number of births. `match_covering_round` states more about the first
round. A certificate can survive a finite target schedule only at an
index that the schedule omitted. All pending parents are active at the
start, so a covering round spends all of them. The resulting target
length reaches the initial pool length plus the initial certificate
count. Pool length is nondecreasing, so every positive reblocked
boundary has zero remaining certificates.

## Reblocking and coverage

The family instantiates the ranked reblocking proof also used by the
one-fork adapter. Synchronous target returns and equal pool lengths
make every active source index active on the target at a related
boundary. If a fair target round selects such an index and the source
schedule omits it, its source lookup stays live and the target rank
strictly drops. This works even if another slot forks in the round.
If the entire source match is empty, there can be no growth and the
sum of the target ranks strictly decreases. The proof groups a finite
number of target rounds until the source schedule is nonempty and
covers every slot active at its own start. Every chosen source prefix
passes reachable safety to its real endpoint.
[One-fork fair rounds](pldi25-example18-fork-fair-rounds.md)

A child has no coverage obligation at a boundary before it exists.
At a later boundary it participates if it is still active.
`owed_after_omission` uses lookup preservation on actual steps to carry
a live slot skipped through the end of a round into the next boundary's
coverage obligations. The checked aliased InitCall fixture takes two
births in the round `[1, 3, 2, 0]`. The first child stores before the
second birth. Both children are absent at the first boundary and live
alongside the three old slots at the next one. On each side, the next
actual round `[0, 1, 2, 3, 4]` covers all five. Lean also checks that
the general covering-round matcher reaches a five-slot source pool.
[Checked schedules](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Checks.lean)

The infinite-run result is conditional. The checked schedules are
finite, and the admitted caller, parent, and child scripts remain the
existing straight-line language. The result is for finitely many
initially certified, independent births. Looping readers, nested
forks, unbounded spawning, and contextual refinement are outside its
scope.

## Frozen anchors

The archive `coq_artifact.zip` has SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
Under `coq_artifact/simuliris/theories`, see
`simulation/language.v:506–521` for indexed replacement and append,
`simulation/fairness.v:127–162,202–207` for old-slot activity and
start-of-round coverage, and `simulation/fairness_adequacy.v:540–574,679–692`
and `simulation/adequacy.v:216–231` for fair transfer.
`simulation/closed_sim.v:41–54,235–248` pairs children in the positive
source branch, and `tree_borrows/expr_semantics.v:476–477` gives the
fork reduction.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)
