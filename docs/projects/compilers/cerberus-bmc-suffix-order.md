# Scoped raw order for the scalar reader suffix

`TypedBranch.Continuation.Order.resolve` walks the selected typed reader and
its scoped inline expansions. `Chain.Producer.walkComputedSuffix` combines
that traversal with the evaluated guard traversal and the checked store
prefix. It no longer takes a raw suffix relation. The cut-based APIs remain
available. The two traversals must have identical full action-ID lists, not
just identical active rows.

The reference is Cerberus
[`b3e11ea334e95359907d4abf9194f0e7fedc6c6a`](https://github.com/rems-project/cerberus/tree/b3e11ea334e95359907d4abf9194f0e7fedc6c6a):
[`do_actions_e`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L4858-L4944),
[`do_po_e`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml#L4987-L5073),
and the [fold/cons Cartesian product](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_utils.ml#L242-L247).
The order pass does not read branch guards or drop bits. `Eif` concatenates
both child orders without cross edges. `Esave` and `Erun` visit their expanded
child in the same scope as the guard pass. Loads and stores have no internal
order edges; the resolver rejects the RMW clauses and unsupported syntax.

A sequence first resolves both subtrees, then demands their ordered ID lists
from the two child UIDs. `Tree.replay_iff` gives the exact finite cache contract:
each read must match the independently resolved child list, and emitted IDs
must be distinct. The cache supplies neither the edge list nor polarity.
`Ewseq` crosses the left effective-positive list with all right IDs. `Esseq`
crosses all left IDs and promotes them for enclosing weak sequences. The
cross-product precedes the left and right internal edge lists, in the pin's
fold/cons order. `Tree.effective` proves that looking up initial positive
assignments and strong-sequence promotions and filtering the original ID list
produces the effective-positive subsequence. All writes name subtree IDs
(`Tree.writes_subset`), so under ID uniqueness, sibling writes cannot
interfere. Syntax polarity is not rewritten. `walkComputedSuffix_exact`
identifies the composed raw list as the ordered prefix contribution followed
by the resolved suffix plan.

The empty-prefix regression compares that exact computed reader slice to the
unchanged independent raw-order receipt, including both arms. The receipt
has no child UID cache or inline map: the test uses synthetic nonleaf UIDs,
inline entries, and matching child lists. Reversing one multi-action list
must be rejected. Changing the condition does not change raw order. A
separate synthetic nested strong/weak sequence checks that promotion of a
negative action is visible to the enclosing weak sequence and that the
Cartesian list order does not depend on numerical ID order.

Real upstream correspondence still needs the actual owner-scoped UIDs,
inline/condition provenance, and the singleton emission/initial action-map
facts. The resolver works on the serial fragment with no interfering
external writes; it does not model arbitrary OCaml map overwrites. This is
raw candidate order before `mk_preexec`; endpoint lookup, thread/parent
partition and dependency projection are distinct obligations. No installed
SMT or full producer parity is claimed.
