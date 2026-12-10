# Interleaved InitCall prefix for PLDI 2025 Example 18

`Entry.Interleaved.literal_prefixes` checks the twelve main selections
from the literal `InitCall` on each side to the Reserved call to `f`.
It uses the singleton incoming `RootReferent`, state well-formedness,
related public byte, ownership bounds, and the model's related
straight-line callee tables and public-write conditions. Every step
records its actual entry head and evaluation context. The head
footprint is the incoming referent and the local pointer cell at the
block returned by allocation.
[Lean statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/Thms.lean)
[Scheduled entry](https://github.com/hiloopai/silmaril-lean/pull/6324)

## Reciprocal interference

The peer writes one already allocated public byte. Its block must
differ from the incoming referent and each allowed callee write block.
Its `StablePermit` requires a one-byte write with a fixed-point tree
update and a block free of protected nodes. The peer's allocated byte
and the original fresh-block bound force separation from the new
local cell. `fresh_overwrite` preserves the selector because the
overwrite leaves the heap domain unchanged, and the peer store
leaves the block map and fresh call and tag counters unchanged.

`transport` replays the certified prefix after that overwrite.
The local copy, initialization and retag read their original bytes
and trees. The resulting state is the original endpoint with the
peer byte overwritten. In the other direction `advance` compares
any actual combined-runtime main reduction to the certified successor
using `Scheduled.primitive_unique`. It preserves the peer byte and
exact peer tree. The unprotected-tree condition in `StablePermit`
keeps the peer write valid when `InitCall` changes the live call set.

`commute_store` gives the physical schedules `[0, 1]` and `[1, 0]`
from the same adjacent main/store pair, reaching identical threads
and shared state. `insert_store` admits the store at any cut, including
before `InitCall` or between reductions of allocation or retag.

## Reached adapter handoff

`literal_interleaving` checks the physical schedule
`[0, 1] ++ List.replicate 11 0` on both sides. The running peer writes
`2` over `1` after `InitCall` and before allocation. The endpoint
derives the adapter's `Policy` and `StablePools` at the Reserved
main with the peer's poison let still running. The new ownership
token names only the incoming referent, and the local heaplet names
the fresh cell, so neither makes the peer byte private.

`reserved_peer_grammar` checks the admitted source syntax of both
handoff slots. Given `PoolSafe Scheduled.Step` at the literal source
pool, `source_handoff_safe` derives `PoolSafe Activation.Step` at
this reached pool. The proof lifts an Activation suffix to the
combined runtime at the same selections and endpoints, uses the
original safety hypothesis to obtain a successor, and uses the
grammar to show that the successor is an Activation step. The
physical adapter then applies from the reached pair through the
post-`f` activation and later phases.
[Source safety transport](https://github.com/hiloopai/silmaril-lean/pull/6338)
[Physical adapter](pldi25-example18-two-slot-adapter.md)

## Matching every physical selection

`PrefixPools` holds the paired remaining literal prefixes and their
Reserved endpoints, the remaining related peer script, and both
operational permits. `literal_paired` derives this invariant at the
two InitCall pools with twelve main selections remaining. It obtains
the disjointness policy from the initial public view, the already
allocated peer byte, and the callee write policy.

`prefix_step` inverts an actual `Scheduled.Step` at the selected slot.
A main selection consumes one certified head on each side. A peer
store uses the actual store inversion, replays the remaining prefixes
after the respective overwrites, and updates their Reserved endpoint
relation. A poison-discard let advances to the next store or to the
empty return without changing shared state. The peer may return while
the main is still in entry. Every such selection is matched at the
same index by one physical source step.

At zero remaining main selections, `safe_handoff` derives the
adapter relation and its source safety from any matched source
schedule and the initial combined-runtime safety premise.
`physicalSimulation` joins the two cases in a single simulation on
`Scheduled.Step`. During entry, the unselected slot retains its
rank. After entry, the source continuation grammar converts
combined-runtime safety to Activation safety. The adapter's readiness
and the combined-step inversion identify actual target steps as
Activation steps. Matched source steps lift back to the combined
runtime and preserve the source grammar. The post-entry per-slot
rank therefore supplies the strict decrease on a stutter.

The simulation matches every finite mixed target schedule in order
with `MatchesSchedule`. `init_call_adequacy` derives target pool safety
from literal source pool safety and matches returns in either slot
without further source completion. At slot zero the observation
includes the published byte and call erasure. At slot one it observes
the empty return.

`match_fair_rounds` applies the physical round theorem to the same
relation from literal entry. A source round selects every slot active
at its start, and corresponds to a contiguous nonempty interval of
target rounds starting from round zero. A round can include the entry
handoff. Synchronous returns and the per-slot rank allow the coverage
proof to continue across the handoff without projecting either slot
away. This yields the fair-divergence implication in
`init_call_adequacy`.

The scope is singleton-root entry, related installed straight-line
callees, and one finite no-fork peer script over a disjoint public
byte. The initial source pool safety and the operational write
permits are explicit premises. Alias-aware activation, arbitrary
peers, Iris, and contextual refinement are outside this result.
[Simulation statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/Simulation/Thms.lean)
[Literal entry statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/Simulation/Init/Thms.lean)

## Frozen artifact

The archive SHA-256 is
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
Under `coq_artifact/simuliris/theories`, the entry expressions and
proof are in
`tree_borrows/examples/protected/mutable_reorder_write_up_activated_paper.v:9–48,59–110`.
The allocation and retag macros are in `tree_borrows/examples/lib.v:7–21,36–65`.
The head rules are in `tree_borrows/expr_semantics.v:417–441,460–463,481–519,529–533`,
with borrow operations in `tree_borrows/bor_semantics.v:780–809,882–898,918–946,965–969`.
The physical schedule and fair-round definitions are in
`simulation/language.v:506–521` and `simulation/fairness.v:202–207`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)
