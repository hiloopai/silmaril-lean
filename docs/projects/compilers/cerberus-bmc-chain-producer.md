# Scalar serial producer: checked store prefix

`Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Thms`
replays the outer strong sequences of any checked `Chain.Spine`, with a cut at
the reader suffix. It does not use the generic Preexec adapter or its rank IDs.

The reference is Cerberus commit `b3e11ea334e95359907d4abf9194f0e7fedc6c6a`,
[`backend/bmc/bmc_incremental.ml`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_incremental.ml)
(`BmcDropCont.drop_cont_e`, `do_actions_e`, `do_po_e`, `mk_preexec`). In the
prefix only, the checked left shape is `Ebound(Eaction(Pos, Store ...))`. The
leaf emits one action and drops no continuation; `Ebound` forwards the leaf.
Consequently the `Esseq` right-hand guard is conjoined with true, and the left
`do_po_e` promotion is already satisfied. These are the evaluated Boolean
clauses for this shape, not claims about the syntax or evaluation of arbitrary
installed SMT terms. The suffix can contain inline `Esave`/`Erun`, guard
bindings and weak sequencing. `CorePreexec.Body` already models action and
order composition for `Eif` given the two evaluated arm guards and for
sequencing given the left drop result; those composition results do not
establish how the suffix obtains these inputs from the pinned translator.

* `Tables` separates the owner-local path-to-UID lookup, singleton leaf
  emission, and UID-to-list cache. `walk` checks the two child caches against
  the resolved left leaf and the recursively emitted right inventory, in list
  order. It does not substitute a rank for an upstream ID.
* `walk_exact` proves that the added actions are precisely the reindexed
  checked store paths with true guards. It gives the exact ordered raw edge
  list: singleton Cartesian products (reverse target order in the pin), then
  the original suffix order. `mem_prefixPo` characterizes every added edge
  by an earlier prefix occurrence and a later body occurrence, independently
  of activity and numerical ID order.
* `walk_inventory` joins this to the checked whole-body inventory with only a
  suffix leaf-ID premise. `prefix_filter` shows that no added edge disappears
  in the `mk_preexec` same-thread filter if the resolved entries all have one
  reader thread. The premise concerns the action map, not only the supplied
  action list. The initializer, `asw`, and dependency projection are outside
  this result.

The list equalities don't require UID or action-ID injectivity. For an actual
invocation, the path lookup must refer to the right owner/inlining scope with
unambiguous UIDs; the intermediate singleton write and child lists must be
from that invocation, and the final ID-to-action map must resolve those IDs
with their roles and thread intact. Those facts are not a consequence of a
successful synthetic replay. Likewise, the incoming suffix's guards and
internal order are not inferred by this proof.

`tests/cerberus/BmcChainProducer.lean` compares the empty-prefix boundary to
unchanged leaf provenance and the reader slice of the independent raw order
receipt. The normalized branch walk supplies the candidate suffix; that
check does not validate its guards. A separately labeled synthetic two-store
case exercises distinct leaf/child UIDs, nonmonotone action IDs, an inactive
arm retained in order, and rejection of a permuted right cache. It is not an
upstream capture.

The next bridge is the reader suffix: resolve leaves across the pinned inline
continuations and relate the actual ordered branch and drop-continuation
terms to guards in one admitted pre-block valuation. That would let the
suffix inputs be derived rather than supplied. Neither this prefix result
nor the empty fixture establishes generation completeness, execution parity,
or installed SMT staging equivalence.
