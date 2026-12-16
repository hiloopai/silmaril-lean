# Which returns does the SC scheduler see?

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.6,
4.11–4.12, revision `5f29657e4c03b9bd407e591ba9a912bad3c82c35`.
See the [notice](../../../../NOTICES/KrishnaswamiSSA/README.md).
These independent Silmaril results use Krishnaswami’s SC trees, scheduler,
parts, open tests and [indexed run validity](run-validity-bridge.md).

The [closed-outcome proof](closed-outcomes.md) gives the step and run
correspondence. **W1 can be dropped.** For an order on fault-free trees,
one can also replace validity of the upper tree by a restriction on *who*
returns. In particular this restriction holds for region denotations.

## From reachable states to scheduler outcomes

Names are infinite with decidable equality. Resources form a nominal
separation algebra. The usual nominal instances for formulas, action
arguments, replies and results are retained. All comparisons use the
stationary frame, an empty initial table and no principal run token.

| Claim | Evidence in `SSA.Refinement.SchedulerAdequacy` |
| --- | --- |
| Support of code through a split | [`TreeNames.step`, `.reach`][heads] use the reply’s support or the fresh id. An environment move preserves all live trees. No equality between the support of a product and the union of its factors’ supports (W1) is needed. |
| P5 from validity | [`of_validRuns`][api] constructs `ClosedOutcomes.Related` with the *same indexed post*. The named start and fit suffice. More generally `of_prefixes` takes just supported code, known main and run-token ids, fit, and fault and outbox tests after each stationary prefix. `noToken_reach` and `okAt_iff` rule out principal stop. |
| P6 under the no-fault order | [`PrincipalAt`][defs] checks that every reachable outbox in this frame has only the principal id. `principal_down` transfers the upper bound on ids using the [outbox recorder](outbox.md). `of_domain` initializes the same indexed simulation with unrestricted values. |
| A structural sufficient condition | [`childStops_out`, `childStops_returns`][heads] follow every thread, including detached and nested children. `Tree.ChildStops` forbids a return leaf below a child edge. It imposes no termination condition. [`inclusion_of_childStops`, `equality_of_childStops`][api] need this property on just one side. |

For P5, apply `Related.exits`, `.divergence`, `.excludes_faults` or
`.blocked_iff` with equivariance. `.ends` also uses no-invention and
support of the initial whole to recover the private names of the result.

For P6, `inclusion_iff` assumes equivariance, no-invention and the
five-clause `NoFault.LeS`. At a named fitting start with `PrincipalAt`
on the upper tree, neither scheduler faults. Inclusion holds exactly
when a reachable empty base action below implies joint deadlock or a
reachable empty base action above. The witnesses may be different runs.
Under I0 (`M.step a w ≠ some ∅` everywhere), `inclusion` works beside
any compatible heap frame from the upper principal-only outbox post.
It uses no guarantee about stops in other environments.

The [two-return example](no-fault.md) explains why principal-only
returns cannot simply be read off local fault freedom. These are SC
results. They make no fairness, program-context congruence or RA claim.

## Use the public interface

```lean
import Silmaril.SSA.Refinement.SchedulerAdequacy.Thms
open SSA.Refinement
#check SchedulerAdequacy.of_validRuns
#check ClosedOutcomes.Related.ends
#check SchedulerAdequacy.inclusion_iff
#check SchedulerAdequacy.inclusion_of_childStops
```

The [clients][tests] recover divergence from the indexed triple and
apply `SSA.Ref.CTm9BA.den_childStops` to the upper region.

```sh
make check CHECK_TARGETS="+Silmaril.SSA.Refinement.SchedulerAdequacy.Tests"
lake env leanchecker --fresh Silmaril.SSA.Refinement.SchedulerAdequacy.Tests
```

[defs]: ../../../../Silmaril/SSA/Refinement/SchedulerAdequacy/Defs.lean
[heads]: ../../../../Silmaril/SSA/Refinement/SchedulerAdequacy/Prefixes.lean
[api]: ../../../../Silmaril/SSA/Refinement/SchedulerAdequacy/Thms.lean
[tests]: ../../../../Silmaril/SSA/Refinement/SchedulerAdequacy/Tests.lean
