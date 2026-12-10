# Two nested protected scopes in Example 18

`Nested.acquire_both` starts in the paired parent Reserved world, with
`StateWF` on the target, numeric bounds for the incoming owners, and two
certified public singleton reborrow sites. Their blocks are disjoint from
each other, the parent referent, the private cell, and all admitted callee
store sites. The first physical `InitCall` and mutable function-entry retag
produce the outer owner entry. The second pair takes its IDs from that
successor and extends the resulting owner map. Each local step includes
inversion of all target reductions at its stated redex.

`Nested.close_inner` runs the initialized byte's implicit read and removes
the inner call. Its exact successor still has the outer Reserved tree
and strong protector. `Nested.outer_read` certifies the outer child's own
tag while both scopes are live. `Nested.close_both` uses that successor for
the outer close, restores the original owner map in LIFO order, and
certifies both retained tags on each site. The closed tags retain their
historical protector IDs in the trees, with both calls inactive.
`Nested.transport_read` carries a public read certificate on a third
block through both owner erasures and implicit reads.

`Nested.match_peer` matches every actual step of a certified disjoint peer
while both scopes are live. It preserves the live scope pair and the peer
permits. `Nested.peer_then_closes_and_copies` checks the physical two-slot
schedule `[1, 0, 0, 0, 0, 0]` from the two-live phase. The peer performs a
literal paired store, then the caller closes inner and outer, discards the
two poison results, and copies the inner byte through either retained tag.
The two returns are scalar-related.

The fixed-pool adequacy seam remains a caller phase relating the literal
nested body and its continuations to these local steps. It needs to carry
the outer frame while binding and retagging the empty inner scope, match
each two-live and outer-only residual under peer interleavings, and rebuild
the parent Reserved and cleanup evidence after the final resumed copy.
That caller relation would plug into the existing no-fork physical-rank
and source-`PoolSafe` obligations. The checked interleaving starts with both
scopes live.

The frozen [PLDI25 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)
has SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
Under `coq_artifact/simuliris/theories`, `tree_borrows/expr_semantics.v:460–504`
gives the expression rules for binding, opening, closing, copying and
writing. `tree_borrows/bor_semantics.v:329–369,934–946,965–977` gives the read
table, fresh retag followed by initialization read, and the implicit close
read before call erasure. The open-call boundary is
`tree_borrows/examples/protected/mutable_reorder_write_up_activated_paper.v:94–114`.

[Theorem header](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Callee/Read/Body/Scoped/Protected/Nested/Thms.lean)
