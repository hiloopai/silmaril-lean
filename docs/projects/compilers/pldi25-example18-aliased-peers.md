# Aliased Example 18 entry with physical peers

`FinitePools.Aliases.init_call_adequacy` starts at literal InitCall on
both original physical pools. It derives the checked twelve-step
prefix and its aliased Reserved endpoint from `RootWithAliases`,
state well-formedness, the incoming relation and ownership bounds,
and the existing related straight-line callee tables. The existing
`FinitePools.Policy` and `Frames` supply pairwise-disjoint block
footprints with one-byte permits for each listed place. Actual
allocation freshness separates the local pointer cell from every
peer footprint.
[InitCall statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Aliases/Init/Thms.lean)
[Aliased one-slot entry](pldi25-example18-aliased-entry.md)

## Shared state and selected steps

The finite-pool adapter takes a caller phase relation, its selected
step rules, and their exact effects on peer frames. The original
singleton-root instance uses the same adapter. The aliased instance
derives the selected-step premise from the original callee matcher,
the literal copy and dereference reductions, and the checked cousin
write. The selected source match is fixed before quantifying over
all peer places. The cousin write changes the referent byte and its
ordered tree. At each disjoint peer place both the actual byte and
its tree are preserved. The following poison let enters the existing
Active phase, whose effect theorem covers the rest of the caller.

A selected peer store replays the certified entry suffix after its
actual overwrite. At a Reserved endpoint it preserves the aliased
caller world, heap domain, local cleanup, and exact cousin allocation.
The same preservation applies between the steps of activation. The
peer's store or discard is matched at the original index, and every
other slot retains its thread. The peer language and frame update
are those of the finite-footprint proof.
[Aliased step statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Aliases/Thms.lean)
[Finite-footprint peers](pldi25-example18-finite-pools.md)

## Projection and observations

`replay_slot` extracts the local run from an actual singleton
schedule and replays it at the chosen physical index using the same
shared states. `project_reached_safe` composes this replay with the
actual schedule reaching that physical pool. At the aliased handoff
the source continuation grammar transports combined-runtime safety
to Activation safety. The pool adapter projects that safety before
the selected caller match. At the write redex the singleton safety
gives an actual source reduction, which determines the source
successor and justifies the corresponding target cousin write.

Under source pool safety, the original scheduler theorem gives
target safety, matched returns at each physical slot, and transfer
of fair divergence. `match_fair_rounds` preserves active-slot
coverage even in a round that crosses the handoff. The slot-zero
observation includes the published byte and erased call token.
Peer returns observe their empty result.
[Projection and replay statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Adapter/Thms.lean)

The concrete check starts with a root and an old lazy Disabled
descendant on block 1, with two running peers on separate
footprints. Each actual run takes twelve main entry selections,
two selections to dispatch and return from `f`, then one selection
of slot one to write 20 to block 2. The write occurs before the
first copy of activation. The check also matches that schedule
through the aliased adapter under the source-safety premise.
[Checked client](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Checks.lean)

The result covers the stable-entry alias class and the existing
related straight-line result, store, and administrative-let callee
language. It uses fixed disjoint no-fork peer footprints. The separate
public-read extension, Iris, and contextual refinement are outside
this result.

## Frozen anchors

The artifact archive SHA-256 is
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
Under `coq_artifact/simuliris/theories`, the literal ordering and
proof are in
`tree_borrows/examples/protected/mutable_reorder_write_up_activated_paper.v:9–48,59–113`.
The ordered tree replay is in `tree_borrows/tree.v:22–54,141–151`.
The source-safety write and replay are in
`tree_borrows/step_laws/steps_unique.v:245–269,319–370`.
Indexed selections, fair rounds, and the scheduler conclusions
are in `simulation/language.v:506–521`,
`simulation/fairness.v:202–207`, and
`simulation/adequacy.v:42–75,112–155,191–231,261–286`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)
