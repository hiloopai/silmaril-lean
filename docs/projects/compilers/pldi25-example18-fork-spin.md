# A looping peer in the Example 18 fork family

`Fork.Family.Spin.match_step` matches every actual target selection by
one source selection at the same physical index. The initial and
successor pools carry a finite family of certified independent forks,
finite store scripts, and one designated recursive peer. Slot zero has
returned on both sides and retains the Example 18 `PostExit` state
relation. The recursive peer owns one public byte in a block disjoint
from the other peer footprints, the caller's referent and temporary
cell, and the model's permitted callee writes.
[Statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Fork/Family/Spin/Thms.lean)

`match_ordinary` inverts a physical step, then matches the selected
script or the recursive peer's dispatch, store, or discard. The store
uses a stable, unprotected permit on each side and related stored values.
Disjoint blocks preserve the concrete byte and tree of every unselected
peer. The overwrite also preserves the post-exit public byte and ended
call facts. The pending fork code, splits, and their write permits
remain available. `match_birth` reuses the family certificate for the
split and append. The birth preserves the loop phase at its original
index and leaves shared state unchanged. A proof view replaces the
loop thread by a returned value to use the finite family certificates.
Physical steps and observations of activity use the original pools
throughout.
[Loop steps](https://github.com/hiloopai/silmaril-lean/pull/6477)
[Family certificates](pldi25-example18-fork-family.md)

`match_steps` preserves the entire finite selection list and the sum
of pool length and remaining certificates. `match_rounds` instantiates
the existing growth-aware reblocking proof with reachable safety on
the actual source pool. The related source's active slots are active
on the target at each matched boundary. Every transition consumes a
source selection, including a birth, so the rank clause for omitted
source selections is unreachable in this fragment. Each source round
covers its starting active slots, including a child if it is already
present and live. Its selection list aligns with a nonempty contiguous
interval of target rounds.
[Growth-aware round matcher](pldi25-example18-family-fair-rounds.md)

## Checked infinite run

The fixture starts with two pending fork parents at slots 1 and 2 and
the looping peer at slot 3. Its first round, `[3, 1, 4, 2, 3]`, dispatches
the loop, births slot 4, runs slot 4's store, births slot 5, and runs
the loop's store. The next round, `[1, 2, 3, 4, 5, 5]`, selects both
children and returns them. Each later round is `[3, 3, 3]`, an actual
dispatch, write, and discard on the same six-slot pool. The fixture
checks fair coverage of all three kinds of boundaries. Its source has
the same installed table and initial pool, so `target_safe` discharges
reachable source safety and the round theorem produces a fair source
run.
[Checked client](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Checks.lean)

The theorem starts after the caller has returned. A live caller would
need a call-table admissibility proof that can ignore the recursive
entry when dispatching its finite callees. Read-enabled callees, nested
or unbounded forks, and contextual refinement are outside this result.

## Frozen anchors

The archive `coq_artifact.zip` has SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
Under `coq_artifact/simuliris/theories`,
`tree_borrows/expr_semantics.v:460–477,498–504` gives let discard,
named call, fork, and write. `simulation/language.v:506–521` gives
indexed replacement and append. `simulation/fairness.v:127–162,202–207`
gives activity and start-of-round coverage.
`simulation/fairness_adequacy.v:679–692` and
`simulation/adequacy.v:216–231` give fair transfer under source safety.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)
