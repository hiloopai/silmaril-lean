# Example 18 peer fork on physical pools

The frozen Tree Borrows `ForkPS` returns poison, leaves shared state
unchanged, and spawns the operand as a single expression. The operand
has no evaluation-context frame. Simuliris first replaces the selected
slot with the primitive continuation, then appends the children in
spawn order. The caller's evaluation context wraps only the
continuation. The closed simulation's positive source branch pairs
children in that same order. Its zero-source branch requires an empty
spawn list.

Lean's `Source.PrimStep` already carries a spawn list and leaves the
spawned expressions outside the surrounding context. `HeadEnvelope`
only records a possible fork input shape. The new `Fork.Head` adds the
exact frozen transition to the checked `Scheduled.Head` rules.
`Fork.Step` lifts that primitive to the existing `Concurrent.Pool`
through replacement and ordered append, converting each child through
the existing `asThread` value classification. `empty_step_iff` recovers
the fixed-slot `Concurrent.PoolStep` over `Scheduled.Step`.
[Step and simulation statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Fork/Thms.lean)

## Checked handoff

The selected peer is an anonymous let with a fork RHS. Its parent
continuations and child operands are independently paired in the
existing finite store-script grammar. Their footprints concatenate to
the old peer footprint and are disjoint by block. The old policy
already separates that union from the main's protected regions,
callee writes, and other peer footprints. The two states supply write
permits over the union.

`fork_selected_inv` inverts every actual target edge at this selected
syntax. `match_peer_fork` constructs one source edge at the same index.
The selected slot retains the poison-discard parent. Each child is
appended at the common old pool length, and both child lookups carry
the corresponding script. Every other old lookup and the full shared
states are preserved, including the main slot, its aliased entry or
subsequent phase evidence, and all peer bytes, borrow trees and
permits. The split policy holds at the new indices. The conclusion
reestablishes `FinitePools.Aliases.Related` for the resulting pools.

Every old slot keeps its active status on each side and its target
rank in the existing `physicalRank` measure. The selected parent stays
running through its poison-discard let. The child is active on both
sides if its script begins with a store, or returned on both sides if
its script is empty. The child receives the rank of the actual
appended thread. The fork is a positive source step even though the
selected target rank stays equal.

The checked client forks at physical slot 1 with literal aliased
InitCall still pending at slot 0 and another peer at slot 2. The
parent keeps block 2 and the child gets block 4. Both runs select the
appended slot 3 immediately and observe its store of 40 on block 4
and the unchanged root and old alias tree on block 1.
[Checked client](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Checks.lean)

## Dynamic scheduler boundary

The existing fixed-slot adequacy can start at this handoff under source
safety for its no-fork suffix. To start scheduling while a fork is
pending, a dynamic proof needs reachability and source safety over
append-capable edges, and closure of the pending-fork relation across
all other selected steps before the birth. A dynamic match must align
each appended child with the source birth at the same index and
preserve earlier indices and their observations. It must transport
omitted-slot rank and readiness across other selections even when the
pool grows, and require no growth and strict selected-rank decrease
on a zero-source match.

Simuliris fair rounds cover the active slots at the round's start.
The dynamic proof must transport that coverage to the matched source
round, including across delayed or omitted selections. A birth
during a round adds a coverage obligation at the next boundary where
the child is active. The local birth facts here give aligned status
and initial rank at the append. Extending the fixed-slot rank and
round argument to reachable growing pools remains open. Read-enabled
callees, general forks, Iris state interpretation, and contextual
refinement are outside this bridge.

## Frozen anchors

The archive `coq_artifact.zip` has SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
Under `coq_artifact/simuliris/theories` see
`tree_borrows/expr_semantics.v:89–110,476–477`,
`tree_borrows/examples/protected/mutable_reorder_write_up_activated_paper.v:9–48,59–113`,
`simulation/language.v:506–521`,
`simulation/closed_sim.v:41–54,235–248`,
`simulation/adequacy.v:112–155,216–231`, and
`simulation/fairness.v:202–207`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)
