# Derived action UID caches

`TypedBranch.Continuation.ActionCache` derives the UID-to-action lists from
expanded source occurrences. It neither imports the order tree in its
implementation nor uses `Order.Tree.plan.reads` to populate any entry.
`Chain.Producer.walkDerivedCache` runs source inline registration, derives
the cache for the full source body (including an arbitrary checked store
prefix), and passes it to the existing guarded order producer. Earlier
caller-supplied-cache APIs remain available.

At the pinned Cerberus commit
[`b3e11ea334e95359907d4abf9194f0e7fedc6c6a`](https://github.com/rems-project/cerberus/tree/b3e11ea334e95359907d4abf9194f0e7fedc6c6a),
[`do_actions_e`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L4858-L4944)
visits the children in order, including both arms, then writes the returned
IDs at the current expression UID. A save/run expansion has its own visit
and entry, followed by the caller occurrence's entry. Empty lists are
written too. [`do_po_e`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L5028-L5064)
reads the child UID lists after visiting both children, then resolves IDs
through a separate action map. Effective polarity updates affect the latter
map, not the UID lists.

`visits` records the postorder effect occurrences, giving expansions virtual
child paths. `write` uses `Continuation.eval` on each visited subtree at its
remaining fuel. It does not implement another set of guard equations. This
bounded implementation re-evaluates subtrees rather than memoizing their
results. `derive` rejects any repeated UID in the write log, even identical
writes, so no later visit overwrites the value for an earlier visit. It does
not allocate UIDs or model collisions and overwrites in outside invocations.

`lookup_visit` proves the exact ordered lookup for any visited node. For
both sequence forms `seq_children` locates the actual children, and
`seq_cache` proves the two reads give those children's evaluated inventories
independently of a parent's guard or order. `replay_of_origins` connects
the cache to exact raw order when each order read has a local `ReadOrigin`
witness and emitted IDs are distinct. The witness relates a UID/list to an
actual evaluated visit, not to a final order or activity equivalence.
The executable composition independently compares the read lists and checks
UID and emitted-ID uniqueness; it does not assume that these checks pass.

## Structural read origins

`ActionCache.align` (in `ActionCache/Alignment/Thms.lean`) proves by induction on remaining fuel that
successful `Continuation.eval` and `Order.resolve` on the same scoped body
produce equal full ordered ID lists. It constructs the source visit log and
proves every order read's `ReadOrigin`. For a sequence, the two new reads
use the roots of the actual child visits and the inductive ID equalities.
It concatenates both conditional arms without filtering inactive actions;
unary wrappers and virtual `save`/`run` children keep their own paths. A
second list induction handles `unseq`, and the admitted silent `case` and
`nd` forms. Neither traversal calls the other.

`replay_derived` therefore needs only successful common-fuel traversals,
a successful source-derived cache (which has checked occurrence UID
freshness), and distinct emitted IDs. It does not take a read-origin or
list-matching premise. `Spine.readerVisits` embeds the reader visit log
in any checked prefix traversal: starting with fuel `n + stores.length`
leaves exactly `n` at the relocated reader. `Spine.replay_reader` uses this
subvisit result to prove reader replay from the full body cache at the
remaining fuel. The executable still checks the lists and has not been
changed to use the reduced suffix fuel; relating its separate full-fuel
suffix call to the reduced-fuel one would need a fuel-stability theorem.
The existing prefix checks are also retained.

Actual upstream UID allocation, SSA and condition provenance, final action
map and dependency projection, coverage beyond the common accepted
fragment, and full upstream/installed SMT parity remain separate.

The unchanged empty-prefix activity and raw-order receipts are checked with
derived tables. A synthetic duplicate UID is rejected, and a permuted cache
entry is rejected by order replay. A synthetic two-store test runs the whole
composed producer with no incoming child cache. The scope keys in these
tests are not evidence of upstream UID allocation.
