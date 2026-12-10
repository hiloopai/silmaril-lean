# Finite descendant forks in the Example 18 growing pool

`Fork.Family.Spin.Tree.literal_related` starts from literal aliased
`InitCall` with the existing straight-line caller, one certified store
loop, and a finite list of pending fork trees. Both the parent continuation
and the child can start a finite no-fork script or inherit a pending fork.
Each split checks block disjointness between the entire parent and child
footprints, including blocks reserved for either subplan.
`Plan.prefixed` admits finite one-byte reads and stores before any
certified fork. A `ScopedPrefix` nests named copy lets and store
continuations. A store takes a related literal pair or a variable
from the lexical scope. Every accessed place belongs to the
pending slot's current footprint.
[Theorem statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Fork/Family/Spin/Tree/Thms.lean)

## Birth, framing and rank

`match_birth` inverts an actual runtime selection at the certified
parent and takes a physical source fork at the same index. Both pools
append the child at the old pool length, with unchanged shared state
and unchanged lookups at every unselected old slot.
`child_certificate` checks the child's code and footprint at the
fresh slot. `parent_certificate` checks the same-index continuation
under the let that discards the fork's poison result. The selected fork
is consumed, and the other pending certificates retain their positions
and splits. `match_prefix` inverts an actual non-spawning selection
and steps the source at the same index. A copy uses the stable write
permit to derive a read that preserves the borrow tree. The public byte
relation supplies the related scalars for the residual named lets.
`scoped_substitute` proves by induction that the runtime substitution
agrees with extending the compiled body's bindings. The proof masks
an outer value under an inner let of the same name, following the
runtime shadowing rule. The same binding can supply several later
stores. The enclosing sequencing let puts the following fork outside
the scope. `match_prefix_steps` replays finite ordinary selections
of that physical slot and keeps its plan and footprints.

Only the finite matching view hides pending prefixes and forks. It
reflects the actual shared state after each prefix step, using the
same alias-aware frame transport as ordinary peer stores. Each step
keeps all unselected slot lookups and peer byte and borrow-tree frames.
At literal entry, the pending byte relation follows from `StateRel`
and the existing public-place policy. Each paired write preserves it,
as do caller and other peer steps by the existing frame lemmas. A
split inherits both write permits and public bytes from the selected
union footprint. The caller stays in its current
aliased phase and the loop stays at its original physical index.
Ordinary selections reuse the caller replay, loop steps and peer
framing from #6512. A caller selection preserves each peer byte and
borrow tree, and writes in another slot preserve the unselected
certificates.
[Literal-entry adapter](pldi25-example18-fork-spin-entry.md)

`consume_births` counts every outstanding birth in each remaining
tree, including both subplans and descendants without physical slots.
Prefix steps preserve the plan list and its count. Each actual birth
reaches the certified fork and decreases the count by exactly one.
`ranked_match_step` and `match_steps`
conserve pool length plus this count. Each birth and peer selection
takes one actual source selection. Only an unmatched caller selection
uses the existing strict physical rank decrease.

## Fairness and checked trace

`literal_adequacy` packages finite safety, per-slot observations and
fair transfer from literal aliased `InitCall`. The source premise is
`Finite.Safe` for the installed physical program. It requires an
enabled step for every running slot of every actually reachable
source pool, including appended slots.

`adequacy` already establishes physical target progress and matches
an individual returned slot. The new finite interface matches any
target prefix with one source replay and a `MatchedEndpoint`. At that
endpoint, every running target slot has an actual step, and all
returned target slots have a matching observation on the same source
pool. A caller return observes its empty result, the published byte
and erased call token through `PostExit`. A peer or descendant return
observes its empty result at its physical index. The loop stays live
in both pools while these returns are observed.

`match_rounds` instantiates the existing ranked fair-round matcher
on the actual growing pools, with reachable physical source safety.
It matches source rounds to nonempty contiguous intervals of target
rounds and preserves the current policy and descendant budget at
matched boundaries. Each active source slot is active on the target
at the same index at those boundaries. A child born during a round
is owed a selection if it is still live at the start of a later round.
The packaged fair result adds `MatchedEndpoint` at each reblocked
boundary and transports source safety along the actual fair prefix.
The target boundary paired with source round `k` is at or after target
round `k`. Returned slots cannot be selected and retain their index
across append steps, so a return seen at target round `k` is also
observed in that source round.
[Existing fair-round argument](pldi25-example18-family-fair-rounds.md)

The three-birth client starts with an old alias. Slot one forks, writes
31 to block four, and binds reads from blocks four and three. Slot
four forks with both parent bindings live. The first binding supplies
stores to both blocks and the second then stores 3 to block four after
its own read site has been overwritten. Lean checks both physical
traces, the values 31 at block three and 3 at block four after the
second parent fork, and certificate exhaustion. In the fair client the first round
`[3, 1, 3] ++ replicate 12 0` grows the pool from four slots to five
and takes the caller to Reserved. Both the original parent and its
child are live at the next boundary. The second round includes the
birth between binding both reads and running the dependent stores.
The client uses `literal_adequacy` to observe the caller and the two
fresh descendants at slots 5 and 6 on one finite replay. It checks both
loop steps at those endpoints and all three source returns again on the
matched fair run. The infinite suffix selects the loop on the seven-slot
pool under the same reachable source-safety premise.
[Checked client](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Checks.lean)

The certified grammar uses finite let/copy and store continuations
over one-byte places, with literal or bound store operands. Store
scripts are the leaves. The finite initial plans bound the number of
births, and the caller uses the existing straight-line `f/g` model.

## Frozen anchors

The archive `coq_artifact.zip` has SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
Under `coq_artifact/simuliris/theories`, see
`tree_borrows/expr_semantics.v:11–39,460–477,489–504` for substitution
and the let, call, fork, copy and store steps, and `simulation/language.v:506–521` for indexed
replacement and append. `simulation/closed_sim.v:41–54,235–248`
gives the stutter and positive-source cases and pairs the spawned
children. `simulation/fairness.v:127–162,202–207` gives activity and
start-of-round coverage. `simulation/fairness_adequacy.v:679–692`
gives fair transfer under source safety.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)
