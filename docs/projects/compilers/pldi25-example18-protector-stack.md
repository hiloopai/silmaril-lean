# Finite stacks of strong Reserved protectors

`Protected.Stack.Held` represents the live scopes innermost first. Each
scope is a singleton strong Reserved reborrow at an initialized public
byte. Its block is disjoint from all outer scopes, the parent referent,
the private pointer cell, and admitted callee stores. The owner map
installs entries outermost first. Each outer frame is indexed by the
exact physical state that results from popping the inner frames.
`frame_at` recovers the exact footprint and the live call of any member
in the current source and target states.

`push` obtains the fresh call ID and tag from the actual paired
`InitCall` and function-entry retag. The proof reuses the two-scope
footprint projection at each older frame. `open_pending` and
`retag_pending` give the individual transitions with target inversion.
`overwrite_pending` preserves the pending state across a certified peer
write. While scopes are live, `match_peer` consumes an actual target
selection, matches one physical source step, and preserves all scopes
and the selected peer's permits.

`pop` executes the top implicit read and restores the exact outer
owner map. `unwind` composes all top closes and their poison discards,
returns the parent world with its original owner map, and shows that
every popped strong protector is inactive. The trees retain the
historical tags. `resumed_top` certifies copying through either retained
tag of the innermost scope after the full unwind. `transport_read`
preserves public read certificates on blocks outside the stack.

`three_scopes` checks an actual paired two-slot schedule from related
Reserved parent states and three admitted sites. Twelve caller steps
open and retag the three sites. The peer writes with all three
protectors live. Six caller steps execute the three LIFO implicit closes
and discard their results. The resulting heaps retain the peer write,
all three protectors are inactive, and the original owner map is
restored. This regression specializes the literal call-ID operands to
the actual fresh counters.

The existing literal-entry two-scope fixed-pool theorem now uses
`Held` for its live resources and uses the generic open, retag, peer
frame, and pop. The arbitrary-depth scheduler seam is the caller's CPS
grammar. Its syntax must bind each `InitCall` result, dispatch the
certified retag helper with that ID, and retain the return continuation
that runs `EndCall` with the same ID after its interior body. The
corresponding relation needs to link those substitutions and dispatch
residuals to `Pending` and `Held`, carry disjoint peer footprints for
future as well as live sites, and reconstruct the aliased caller
cleanup and read certificates when the stack reaches empty. A
`PhysicalCallerFor` proof of those clauses can reuse the current
fixed-pool scheduler and its source-safety and rank machinery.

The frozen [PLDI25 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)
has SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
Under `coq_artifact/simuliris/theories`, `tree_borrows/expr_semantics.v:460–472,480–504,529–533`
gives binding, dispatch, opening, closing, stores and retag.
`tree_borrows/bor_semantics.v:780–809,839–864,934–946,965–977` gives
the strong protector, the singleton initialization read, the close
reads, and call-ID erasure. The Example 18 call boundary is
`tree_borrows/examples/protected/mutable_reorder_write_up_activated_paper.v:94–114`.
The fixed-pool scheduler uses selected-slot replacement from
`simulation/language.v:506–522` and fair rounds from
`simulation/fairness.v:127–162,202–207`.

[Stack theorem header](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Callee/Read/Body/Scoped/Protected/Stack/Thms.lean) · [Two-scope fixed-pool theorem](pldi25-example18-nested-adequacy.md)
