# Fixed-pool adequacy for a finite nested scope plan

`Scoped.Protected.CPS.init_call_adequacy` transfers target safety, matching
returns and fair divergence from physical source `PoolSafe` at literal
aliased Example 18 `InitCall`. The plan is a finite ordered list of
certified singleton strong Reserved reborrows. The sites are pairwise
disjoint and separate from the parent referent, its private pointer
cell, peer write footprints, and admitted callee stores. The twelve
literal entry steps replay every site certificate into the Reserved
caller.

For each plan node, `CPS.body` binds an actual `InitCall` result, passes
it to a named helper certified to perform the mutable function-entry
retag, and discards the resulting pointer. It evaluates the remaining
plan inside a continuation using that same ID for `EndCall`. The next
scope shadows the binder. The substitution lemma proves that binding
an outer ID leaves the interior scope's binder intact. Once the plan is
exhausted, the caller performs the implicit reads and closes in LIFO
order, discards the close results, and resumes the Example 18
activation expression.

The residual relation indexes each open or close continuation by the
actual `Stack.Pending` or `Stack.Held` evidence. It carries the caller's
aliased referent, cleanup cell and certified public reads at the exact
projected unwind state. Retag preserves the parent allocations. At the
projected close of a newly opened call, freshness gives the original
call list. Together with disjointness, that transports the public
read certificates. The final pop restores the parent owner map and
supplies the existing activation relation at the actual physical
successor.

`CPS.advance` inverts every actual target step of a certified CPS
residual and supplies one physical source step. The existing fixed-pool
`PhysicalCallerFor` adapter obtains caller readiness from reachable
physical source `PoolSafe`, matches certified peer edges, and uses the
existing rank for omissions in the optimization tail.

`CPS.three_scope_entry` checks the literal twelve-step entry, dispatch
of `f`, and five reductions for each of three scope entries. The looping
peer then dispatches, writes its byte, and discards the store result.
Three closes and their continuations lead to activation ten caller
steps later. The final heap contains the written value. The fixed-pool
matcher derives the source schedule from source safety at literal
entry. The numerical regression places the scopes on blocks 3, 4 and 5
and writes 20 on block 2.

The certified grammar admits a finite chain of nested one-retag
helpers and uses the existing certified `g` bodies on separate public
blocks. The theorem covers fixed no-fork pools.

The frozen [PLDI25 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)
has SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
Under `coq_artifact/simuliris/theories`, `tree_borrows/expr_semantics.v:460–472,480–504,529–533`
gives binding, dispatch, physical call IDs, stores and retag.
`tree_borrows/bor_semantics.v:780–809,839–864,934–946,965–977` gives the
strong protector, initialization read, close reads and call erasure.
The Example 18 boundary is
`tree_borrows/examples/protected/mutable_reorder_write_up_activated_paper.v:94–114`.
`simulation/language.v:506–522` and `simulation/fairness.v:127–162,202–207`
give selected-slot replacement and fair rounds.

[Theorem header](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Readers/Loop/Scoped/Protected/CPS/Thms.lean) · [Stack resource lemmas](pldi25-example18-protector-stack.md)
