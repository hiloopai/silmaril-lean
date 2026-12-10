# Fixed-pool adequacy for two nested Example 18 protectors

`Scoped.Protected.Nested.init_call_adequacy` starts with related well-formed
states and an admitted aliased Example 18 referent. It takes two initialized
public singleton reborrow sites on disjoint blocks. Both sites are also
separate from the parent referent, its private pointer cell, every peer
write footprint, and every admitted callee store. Public reads in `g` use
other blocks. The peers use the existing fixed finite-script and recursive
store-loop certificates.

The literal twelve-step entry transports both site certificates to the
Reserved caller. The admitted `f` binds the result of `InitCall` and
dispatches `hOuter` with that call ID. The helper reborrows the outer
site. The next `InitCall` and `hInner` run with the outer protector
live. Both helpers return their concrete reborrow pointers. After the
pointer discards, the caller performs the two implicit close reads in
LIFO order and copies from the inner site's retained root tag. The outer
certificate uses the exact successor of the inner close. The original
parent owner map, private pointer cell, aliased referent and disjoint
public read certificates are available when the returned byte is
discarded and the caller reaches activation.

`advance` proves target progress and inverts each actual target edge of
the nested body. Each edge has exactly one selected source match.
`physical_caller` frames both sites across certified peer writes, even
between the inner close and the resumed copy. The existing scheduler
projects reachable source safety into the physically replayed caller
slot, consumes the peer machine's actual steps, and uses its existing
rank when the activation or suffix omits a source selection.
`match_steps` replays arbitrary actual target schedules, while
`init_call_adequacy` transfers target safety, return observations and
fair divergence under source `PoolSafe` at literal InitCall.

The numerical two-slot check uses public blocks 3 and 4 for the protectors
and block 2 for the looping peer and the admitted `g` read. Twenty-two
caller selections reach the two-live phase. Then the peer dispatches,
stores 20 and discards its poison. Both distinct strong protectors are
still active. The universal matcher supplies the selected source run
from physical source safety at entry.

The checked grammar has one nested pair of singleton strong Reserved
scopes. The explicit inner read runs after both closes. The theorem
covers fixed no-fork pools and certified bodies.

The frozen [PLDI25 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)
has SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
Under `coq_artifact/simuliris/theories`, `tree_borrows/expr_semantics.v:460–472,480–504,529–533`
gives binding, dispatch, physical calls, copying, writing and retag.
`tree_borrows/bor_semantics.v:780–809,839–864,934–946,965–977` gives
fresh strong protection, initialized close accesses and call erasure.
The Example 18 open-call boundary is
`tree_borrows/examples/protected/mutable_reorder_write_up_activated_paper.v:94–114`.
`simulation/language.v:506–522` and `simulation/fairness.v:127–162,202–207`
give selected-slot replacement and fair rounds.

[Theorem header](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Readers/Loop/Scoped/Protected/Nested/Thms.lean) · [Nested protector lemmas](pldi25-example18-nested-protectors.md)
