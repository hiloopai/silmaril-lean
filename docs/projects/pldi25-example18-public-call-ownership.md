# Example 18 public call IDs

This slice implements the public-call registry from frozen `pub_cid_interp`.
The registry has its own full authority for a finite map from call IDs to
unit. A discarded unit fragment is a persistent token at one ID. Each
registered entry pairs that token with one of two cases drawn from
`call_id_is_public`:

- The ID is absent from both live-call sets and strictly below both call
  counters.
- The registry holds the full empty call fragment at the existing
  `CallResource` ghost name. The call world's interpretation connects that
  fragment to the live physical call.

`Public.init` allocates the empty registry. `Public.lookup` derives exact
membership from authority and token validity. `Public.register` transfers a
full empty call fragment into a fresh registry entry and frames unrelated
resources. `Public.register_live` derives registry freshness from the
interpreted call authority and the full fragment. A previous entry's dead
case contradicts source liveness, and its live case would duplicate the
exclusive full fragment.

## Physical lifecycle

Frozen `bor_interp_init_call` derives call-map freshness from the live-call
interpretation and source/target well-formedness. It inserts a full empty
call payload at the shared counter. The existing installed Lean initializer
already inserts that payload from the empty call map. The new
`Public.init_call` inverts physical `InitCall` and transports the registry:
the only new live ID is the old counter, which is too large to revive any
previously issued dead ID. `Public.preserve` also covers any paired effect
that raises the counters monotonically and preserves non-revival.

Frozen public `EndCall` uses the persistent token to find the registry
entry. Source liveness rules out its dead case. The physical removal and
issued-ID premises establish the replacement dead branch, and the recovered
full empty fragment is consumed by deleting the authoritative call-map
entry. Lean's `Public.take_closed` proves the registry transition from both
actual `SuffixStep`s. `Public.end_call` composes it with authoritative deletion
and retains the persistent token and arbitrary frame. The reusable theorem
takes both checked close steps and issued-ID facts. Matching the physical
permission fold in a richer state remains the responsibility of the
physical/world rule.

`Cleanup.EmptyMain.public_call_lifecycle` uses the installed programs and
persistent table ownership from #7305. The protected call first owns a
strong, nonempty payload while the two callees write 0 and 10. The source
then aligns its byte to 0. Publication returns the full empty fragment, which
is registered while the call is still physically live. The existing
`Cleanup.close` consumes the fragment recovered from the registry and
restores the borrow-world slice at the paired closes. Both schedules run
from `Sparse.empty` to the same post-`EndCall` slot in 15 target and 17 source
selections. The postcondition retains the public token and the exact
dead/issued branch. This client concerns the fixed installed schedules.

The Iris-valued scalar relation for unrestricted call-ID results, generalized
borrow world, guarded whole-table correspondence, arbitrary contexts,
divergence, concurrency, and full adequacy remain open. The [source taint
registry](pldi25-example18-taint-ownership.md) is developed separately.

## Frozen anchors

Archive `coq_artifact.zip`, SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

- `tree_borrows/logical_state.v:606–736` gives the public token, registry,
  preservation, extraction at close, and registration. Lines 1264 and
  1507–1533 give the scalar relation and empty-map allocation.
- `tree_borrows/step_laws/steps_refl.v:179–199,253–282` gives creation, shared
  counters, the live-call/WF freshness premise, and public registration.
- `tree_borrows/step_laws/steps_refl_endcall.v:98–124` gives source safety,
  the directional permission fold, issued-ID evidence, and public
  `EndCall` deletion.
