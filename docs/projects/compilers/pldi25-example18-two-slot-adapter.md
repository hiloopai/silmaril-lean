# Two-slot scheduler adapter for PLDI 2025 Example 18

`PhaseScheduler.Peer.Adapter.simulation` supplies the pool-level
scheduler obligations for the original two-slot `Activation.Step`
pools. `reserved_adequacy` starts at the supplied Reserved caller
and a running peer. It proves target safety, matches returns at
either slot, and transfers fair divergence. `match_fair_rounds`
also records the exact correspondence of the physical rounds.
[Physical Lean statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/PhaseScheduler/Peer/Adapter/Physical/Thms.lean)

## Interface with #6249

`Concurrent.LocalSimulation.threadRel` sees the selected thread pair
and `stateRel` sees the physical states and source thread list. The
Example 18 phase relation needs both thread lists together with the
current states. The adapter takes the whole-pool obligations used by
#6249 after lifting its local match to the selected index. It keeps
the original `PoolStep`, `PoolSteps`, `PoolSafe`, and round-based
`FairDiverges` definitions.

`ofLocalSimulation` converts an unchanged #6249 instance with
`FramedFinish` to those obligations. It retains the original pool
relation and per-slot rank and lifts local source steps at the
selected index. When a target value has a running source peer, the
framed completion restores the relation. When both slots have a
value, the original finish rule yields the observation with an
empty source run. The pool-level observation can also depend on
the final physical states.
[Adapter definitions](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/PhaseScheduler/Peer/Adapter/Defs.lean)
[Adapter theorems](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/PhaseScheduler/Peer/Adapter/Thms.lean)
[#6249](https://github.com/hiloopai/silmaril-lean/pull/6249)

## Actual selected steps

The physical instance uses #6341's `StablePools` and reciprocal match
for either selection. Target readiness follows from source pool safety
and the concrete phase or peer progress proof. A scheduler step changes
only the selected target expression. An unselected slot therefore keeps
its syntax rank, and the strict decrease of the total rank on an empty
source match gives a strict decrease at the selected index. At a target
return the source slot is already a value. This discharges the
source-only completion case for these pools.
[Instance and return invariant](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/PhaseScheduler/Peer/Adapter/Physical/Simulation/Thms.lean)
[Reciprocal interference](pldi25-example18-reciprocal-peer.md)

## Schedule and observation guarantees

- A finite target schedule is matched in selection order. For each
  target selection of index `i`, `MatchesSchedule` records zero or
  more consecutive source selections of `i`. Every selected index
  and every endpoint refers to the original physical pools. The
  generic return theorem can append a framed source-only completion
  at the observed index. Example 18 needs zero extra source steps.
- At either observed return both results are empty. For slot zero
  `Observes` also records `PostExit` on the final shared states, with
  the related public byte and erased call token. This holds even
  when the finite schedule includes peer writes after the main
  returned.
- Each fair source round matches a contiguous nonempty interval of
  target rounds starting at the preceding interval's endpoint.
  The first interval starts at target round zero. A source round can
  combine several target rounds. The same `MatchesSchedule` relation
  preserves their concatenated selection order, and the physical
  endpoints stay related. To cover each active source slot, the
  proof uses target fairness and a strict decrease at that slot
  while its source selection is delayed. If a whole matched round
  has no source step, the sum of the ranks decreases. The proof
  constructs fair rounds directly in the two-slot pools.

The concrete instance assumes related installed straight-line
callees, the supplied Reserved frame and site, and physical source
pool safety. It admits one finite no-fork script writing an allocated
public byte in an unprotected block, disjoint from the caller and
all permitted callee writes. Each side supplies a one-byte write
permit whose borrow-tree update is a fixed point. Schedule counts and round boundaries
can differ. The result supplies a pool-level adapter to #6249. A
direct instance of the original factored `Concurrent.LocalSimulation`
record, multi-root `InitCall` entry, forks, arbitrary callees, Iris
and contextual refinement are outside this result.

## Frozen artifact

The archive SHA-256 is
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

Under `coq_artifact/simuliris/theories`, the protected example
`tree_borrows/examples/protected/mutable_reorder_write_up_activated_paper.v:94–136`
gives the caller phases. `simulation/closed_sim.v:35–54` gives the
state-dependent step, stutter and completion clauses.
`simulation/language.v:506–521` gives indexed pool steps and schedules.
`simulation/fairness.v:202–207` gives fair rounds and
`simulation/adequacy.v:42–75,112–155,216–235` gives the scheduler
proof anchors for value completion, matched selections and fair
divergence.
