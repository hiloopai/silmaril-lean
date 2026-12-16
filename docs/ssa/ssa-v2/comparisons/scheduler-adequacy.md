# Which returns does the SC scheduler see?

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.6,
4.11–4.12, revision `5f29657e4c03b9bd407e591ba9a912bad3c82c35`.
See the [notice](../../../../NOTICES/KrishnaswamiSSA/README.md).
These independent Silmaril results use Krishnaswami’s SC trees, scheduler,
parts, open tests and [indexed run validity](run-validity-bridge.md).

The [closed-outcome proof](closed-outcomes.md) gives the step and run
correspondence. **W1 can be dropped.** For an order on fault-free trees,
one can also replace validity of the upper tree by a restriction on *who*
returns. This restriction holds for region denotations. **Local fault
freedom alone does not suffice**, even on the standard heap with I0.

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

## What goes wrong if a child returns?

Section 4.6 uses safety. Section 4.11 proposes keeping just the
no-fault clause (R-f) in the order, and §4.12 calls for P5 from run
validity. The following independent example tests extending P5 and P6
to **all** supported trees on that larger domain. It leaves the results
for valid runs and for regions intact.

The [two-return example](no-fault.md) separates two domains. Here
the difference changes actual scheduler outcomes. In
[`ReturningChild.spawn`][trees] the parent owns `l ↦ 0`, forks with
precise annotations `emp` and `l ↦ 0`, and joins the child. The
child returns unit with the empty part. Only the parent's continuation
after the join varies.

| Parent after the join | Erased scheduler on any heap `w` | [Evidence][child] |
| --- | --- | --- |
| Return unit | Exactly one exit, `Res.mk ∅ ((), w)` | `observed_once` |
| Bottom | Only divergence | `observed_spin` |
| Join the same id again | A fault is possible | `faults_twice` |

In the annotated pool the return puts the child's id in the outbox and
leaves its table entry running. Even a moving observer cannot enable
the join. A stopped child would have to deposit the same exclusive
cell the parent retained (`no_join`). `equivalence` matches all five
tests for **any** two supported continuations of this form. In a
fitting still frame, `child_result` gives a joint deadlock at the
same endpoint as the nonprincipal return. There is no end, divergence
or reachable empty base action (`no_end`, `no_div`, `no_empty`).

The erased scheduler treats the child's return as an ended thread
and consumes the handle. Thus `incomparable` refutes either inclusion
even if both schedulers are fault-free. `fault_gap` refutes fault
exclusion on the larger domain. The calculation requires only
equivariance on the standard heap signature. The [clients][childtests]
use the standard machine and its [I0 theorem](typed-endpoints.md).
This obstruction is independent of the
[empty-action example](closed-outcomes.md#why-i0-matters).

`not_principal` fails the id restriction at **every** fitting still
start. `not_returns`, `not_validRuns` and `not_safe` exclude the
corresponding hypotheses with empty stop post, even allowing every
return value. `not_childStops` excludes the region path property.
No necessity of these sufficient conditions for an individual
comparison is claimed. The results concern SC without fairness.
See the separate proofs for [program contexts](context-order.md) and
[release–acquire safety](closed-over.md).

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

The following client specializes the counterexample to a single cell.

```lean
import Silmaril.SSA.Refinement.SchedulerAdequacy.ReturningChild
open SSA SSA.Refinement SchedulerAdequacy.ReturningChild ClosedOutcomes

example (l : ℕ) :
    let M := Ref.ModelD16.Mt (Std.modelD16 ℕ)
    let h := Heap.single l (.num 0)
    NoFault.EquivS M Std.Fml.sem (fun _ => ∅) {l} (once l) (spin l) (Outbox.N5.part l (.num 0)) ∧
      ¬ observed M (once l) h ⊆ observed M (spin l) h := by
  obtain ⟨eq, _, _, fail, _⟩ :=
    incomparable Std.mt_equivariantD16 (Finset.mem_singleton_self l) (Heap.single l (.num 0))
  exact ⟨eq, fail⟩
```

```sh
m=Silmaril.SSA.Refinement.SchedulerAdequacy
make check CHECK_TARGETS="+$m.Tests +$m.ReturningTests"
lake env leanchecker --fresh "$m.Tests"
lake env leanchecker --fresh "$m.ReturningTests"
```

[defs]: ../../../../Silmaril/SSA/Refinement/SchedulerAdequacy/Defs.lean
[heads]: ../../../../Silmaril/SSA/Refinement/SchedulerAdequacy/Prefixes.lean
[api]: ../../../../Silmaril/SSA/Refinement/SchedulerAdequacy/Thms.lean
[tests]: ../../../../Silmaril/SSA/Refinement/SchedulerAdequacy/Tests.lean
[trees]: ../../../../Silmaril/SSA/Refinement/SchedulerAdequacy/ReturningDefs.lean
[child]: ../../../../Silmaril/SSA/Refinement/SchedulerAdequacy/ReturningChild.lean
[childtests]: ../../../../Silmaril/SSA/Refinement/SchedulerAdequacy/ReturningTests.lean
