# A live Example 18 caller in the growing pool

`Fork.Family.Spin.Entry.literal_related` constructs the combined relation
at literal aliased `InitCall`. It uses the existing paired entry
certificate to derive the fresh temporary block, ordered retag and
Reserved handoff. The initial peer certificates supply stable write
permits, pairwise block-disjoint footprints and certified splits for the
pending forks. A single designated peer executes the existing closed
`spin` dispatch, store and discard cycle at its physical slot.
[Statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Fork/Family/Spin/Thms.lean)

## From actual pool safety to the caller

The base tables satisfy the existing straight-line `Callee.ProgramRel`
and leave the name `spin` free. The physical runtime installs the loop
in those tables. A base step therefore lifts with the same redex,
successor and shared state. In the target direction a base enabled edge
identifies the actual focus even with `spin` installed. In the source
direction the admitted continuation grammar identifies calls at the
focus as `f` or `g`, and excludes a fork there.

The finite matching view parks the loop and pending parents at their
existing indices. `caller_safe` replays its finite schedules on the
actual physical source pool with the installed table. The replay
retains the precise selected indices and shared states, and leaves
the parked physical peers in place. At each queried endpoint, safety
supplies an actual growing-runtime step. The source grammar projects
that step to the base scheduled runtime. The existing handoff and
singleton replay then give `Activation` safety at slot zero. An earlier
entry phase uses its certified literal prefix and does not require
the post-entry grammar.

## Selected steps and fair rounds

`ranked_match_step` consumes one actual source selection for a peer
step or a certified fork birth. A peer store frames the caller at
either the literal prefix or a later phase, preserves every other
peer's concrete byte and borrow tree, and keeps the pending code and
splits. A fork consumes only its selected certificate, preserves old
indices and shared state, and appends a related child. A caller
selection reuses the alias-aware caller matcher, preserving each
listed byte and borrow tree. Only slot zero can take an unmatched
target step, which strictly decreases its existing physical rank
and has an empty spawn list.

`adequacy` transfers reachable safety and return observations on the
actual pools, including returns from children. `match_rounds` uses the
existing ranked growing-pool reblocking theorem under reachable
physical source safety. A boundary carries the caller and peer
relation and conserves the sum of pool length and outstanding
certificates. Every active source slot is active on the target at
related boundaries. An appended child owes a selection once it is
present and live at the start of a round.
[Growing-family fair rounds](pldi25-example18-family-fair-rounds.md)

## Checked client and scope

The client starts with a genuine old alias, two certified pending
forks, and a loop. Its first actual round selects the loop, births
one child, runs that child's store, births the second child, executes
the loop store, and completes the literal caller entry to Reserved.
Both children are live at that boundary, along with the caller. The
next round selects the peers and returns both children, then finishes
the caller. Every remaining round executes the same physical loop's
dispatch, store and discard. The first mixed round is unconditional.
The infinite run and its source match use reachable safety of the
concrete physical source pool as an explicit premise. The fixture uses
constant-return bodies for `f` and `g` and no callee writes. Its caller
completion uses a finite-code rank parameterized by the decreasing
dispatch bodies, independently of the simulation's stutter rank.
[Checked client](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Checks.lean)

The combined semantics uses the original straight-line caller language.
Certified reader/write-body extensions, nested or unbounded forks,
arbitrary contexts and contextual refinement are outside this result.

## Frozen anchors

The archive `coq_artifact.zip` has SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
Under `coq_artifact/simuliris/theories`, see
`tree_borrows/expr_semantics.v:417–441,460–477,481–504,505–510`
for allocation, call and fork, and local memory operations.
`tree_borrows/bor_semantics.v:934–946,965–974` gives the ordered retag
and the call-set changes.
`simulation/closed_sim.v:41–54,235–248` distinguishes unmatched and
matched primitive steps and pairs new children.
`simulation/language.v:506–521`, `simulation/fairness.v:127–162,202–207`,
and `simulation/fairness_adequacy.v:679–692` give indexed pool steps,
start-of-round activity and fair transfer under source safety.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)
