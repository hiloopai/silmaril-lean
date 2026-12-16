# When invariant safety distinguishes executions

**Neel Krishnaswami**, *ssa-v2*, revision
`a2ebf544f396e3308a97fe978015623e04822480`,
`notes/concurrent/invariant-safety.md` §§1.3–1.4, 2(f) and
`notes/concurrent/refinement.md` §§4.1, 4.5, 4.11.
See the [attribution notice](../../../../NOTICES/KrishnaswamiSSA/README.md).
The examples are Krishnaswami’s. The proofs below are independent Silmaril
extensions to the standard heap model. [N5 and outbox refinement](outbox.md)
explain the run predicate and the restrictions on knowledge-dependent posts.
[Scheduler adequacy](scheduler-adequacy.md) shows what changes when a child returns instead of stopping.

## What is observed

Use the [public header](../../../../Silmaril/SSA/Refinement/NaturalOrder/Thms.lean)
and namespace `SSA.Refinement.NaturalOrder`. The names form an infinite type
with decidable equality. For open equality and the positive safety
results at a singleton, the initial knowledge set contains the address. The model is `(Std.modelD16 A).Mt` with
`Std.Fml.sem`, partial safety and the released SC pool.

* `Outbox.Valid` tests every reachable prefix at every named, fitting start
  with a compatible stop token. It checks faults, local framing, principal
  stops and outbox results. It requires no termination or fairness.
* `Pool.ShowsLeS` compares empty-pool ends, reachable environment states,
  autonomous divergence and infinite marked interaction. `Pool.LeSRev` also
  requires both trees to be `SafeDRev` for an unrestricted return post.

## Fork and join

| Claim | Checked scope |
| --- | --- |
| [N6](../../../../Silmaril/SSA/Refinement/NaturalOrder/Transfer.lean) | `runs` preserves the singleton zero cell. `ends` witnesses the exact exit. `not_safe` excludes **every** indexed return and stop post. The universal join test admits 1, so the nonzero branch frees the cell and reads it again. |
| N6 and the order | `observations` proves both directions against unit return with the same part. `outside` rules out **either** comparison in `LeSRev`, including self-comparison. `exchange`, `test_eq` and `decompose` exhibit the lost safety premise of sequencing. `narrow` repairs the transfer by specifying the actual cell. |
| [N7](../../../../Silmaril/SSA/Refinement/NaturalOrder/Wait.lean) | Both annotations denote exactly `emp`. `equiv_bot` and `no_return` hold for every numeral. `safe_iff` nevertheless requires the fixed exit to admit that numeral at `emp`. `separation` instantiates 1 and 0. This refutes the singleton-formula proposal in partial mode. |

For N6, `transfer_shows` specializes the two fork–join simulations to
an immediately stopping child. The continuation only needs safety on the
actual part. Separately, [`valid_bind`](../../../../Silmaril/SSA/Refinement/NaturalOrder/Sequence.lean)
sequences a safe prefix using its narrower reachable return post. It requires
an empty principal stop post, `Tree.ChildStops`, a supported composite,
the same result type on both sides and safety of the continuation at every
allowed result and larger knowledge set. It makes no general congruence
claim for an enlarged domain. [`JointPosts.n6`](../../../../Silmaril/SSA/Refinement/JointPosts/Thms.lean)
gives the five-observation comparison on the no-fault domain.

In [N7](../../../../Silmaril/SSA/Refinement/NaturalOrder/WaitJoint.lean)
the child is bottom. A live return would take one step to a reachable
outbox entry. The empty run post excludes it (`never_returns`).
More generally, `fork_bottom` shows that after any fitting open run
from a singleton fork with a bottom child and a precise, available
transfer, a bottom thread is present or one pool step produces it.
Consequently `N7.diverges` holds at every prefix. The joint-deadlock
test excludes states at bottom and requires that no step be possible.
Thus `joint_bot` and `noFault_wait` preserve the comparison with the
fifth test. `not_total` witnesses failure of run totality even with a
still, empty environment.

## Two increments under a lock

[N8’s tree](../../../../Silmaril/SSA/Refinement/NaturalOrder/CounterDefs.lean)
starts with zero. Two children acquire the same private lock, increment
and release before stopping. Each receives and returns a half share.
After both joins the parent destroys the lock and reads the cell.
The standard values include names. To make the update total,
`next` leaves names unchanged and increments every natural number.
No run from the specified start needs the name branch.

| Claim | Checked scope |
| --- | --- |
| [Actual executions](../../../../Silmaril/SSA/Refinement/NaturalOrder/Runs.lean) | `N8.runs` proves `Outbox.Valid` with the exact pair of numeral 2 and the singleton containing 2. `separation` excludes even the value-only post for every replacement standard lock formula. |
| [Invariant safety](../../../../Silmaril/SSA/Refinement/NaturalOrder/Counter.lean) | `closed` forces successor closure. `necessary` includes every natural. `wildcard` shows that any standard formula admitting two distinct singleton values denotes the whole wildcard cell. `invariant_eq` and `all_exits` apply even to indexed posts, with possibly different knowledge sets at different values. |
| Sharp bound | `safe_iff` characterizes fixed posts for supported lock formulas. The invariant must denote the wildcard and the post must accept **every** value with its matching singleton. `no_bound` rules out any finite numeric upper bound. In particular, 2 is unattainable as an invariant upper bound. |

The execution proof counts completed releases. A stopped but unjoined
child’s share remains in its table entry. Together the two shares
exclude environment access to the lock. The parent retains the handles.
At destruction the count is 2. In the safety proof the child must
instead handle every admissible input. Frame its half up to a full
share, flip the held bit and cancel the framed stop to recover the
written singleton in the invariant.

### Can different fork contracts repair N8?

For `safe_iff` the lock formula is substituted throughout the half-share
contracts. In §2(f) the question is about **any** choice of formulas for
the same program. The [reannotation results](../../../../Silmaril/SSA/Refinement/NaturalOrder/Reannotation.lean)
give the following exact answer for the standard formula grammar.

* `forget_iff` characterizes all trees with the same `Tree.forget` erasure.
  The lock invariant and both entry/stop pairs may vary independently.
  Both forks can use the fresh lock name. The second can also use the
  first handle.
* `annotated_necessary` forces the wildcard invariant and every
  value–cell pair, even for indexed posts, each at some knowledge set.
  `no_annotations` excludes an exit restricted to the numeral 2.
* For a known address and a fixed return post, `erased_safe_iff` proves
  that **some** annotation is safe exactly when the post admits every
  value with its matching singleton. The original half shares suffice.

The first join forces the parent to retain the first handle through the
second fork. If the lock accepted the empty part, both children would
need to own the cell before acquiring. Their transfers are disjoint.
The lock must therefore take the zero cell. Framing each child up to
full lock ownership forces the updated cell into the invariant and
makes the original transfer admissible at that child's join.
`singleton_or_wildcard` leaves only the wildcard once 0 and 1 are admitted.
This argument covers different splits. It does not cover a larger
resource model or added ghost instructions.

### Open equality to a single write

The [serialization proof](../../../../Silmaril/SSA/Refinement/NaturalOrder/Serial.lean)
settles Krishnaswami’s conjecture for the standard SC tree. Let
`serial` write 2 and return 2. At the singleton zero cell, with its
address known, the two trees are equivalent in the following senses.

| Result | What it establishes |
| --- | --- |
| `equiv_serial` | All four released pool observations agree, in both directions and on the invariant-safety domain. `bind_serial` gives the continuation form for supported continuations when both composites are safe. |
| `joint_serial`, `noFault_serial` | Equality also holds with the joint-deadlock test, on both the safety and the [no-fault](no-fault.md) domains. |
| `finish_steps`, `progress`, `total` | From any fitting start the parent can publish the exact result without moving the environment. Every reachable live pool can step. Neither program diverges autonomously or reaches joint deadlock. Infinite marked interference is allowed. |
| Failure of (Q2) | `serial_safe` proves the exact invariant post for the single write. By `forget_iff` and `no_annotations`, even the value-only post fails for every annotation of the locked tree. Thus an invariant post can be lost across open equality. |

There are 17 internal steps to the live return in the locked program and
one in the serial program. The outbox step is common. A stopped child
keeps its share until the join. The environment cannot use the private
entries, so its moves project past them with the same labels and marks.
Numeric writes preserve the support of the framed heap. The
[simulation](../../../../Silmaril/Proofs/SSA/Refinement/NaturalOrder/Simulation.lean)
finishes the target first and uses Krishnaswami’s renaming theorem to
reconcile the different knowledge sets. Each unmatched step spends one
of the remaining steps. This proves semantic equality without assuming
a lock elimination law, syntactic derivability, equal step traces or fairness.

## Reproduce

The [client](../../../../Silmaril/SSA/Refinement/NaturalOrder/Tests.lean)
uses only the public header.

```lean
import Silmaril.SSA.Refinement.NaturalOrder.Thms
open SSA.Refinement.NaturalOrder
#check N6.outside
#check N6.observations
#check N7.separation
#check N7.noFault_wait
#check N8.separation
#check N8.safe_iff
#check N8.erased_safe_iff
#check N8.finish_steps
#check N8.noFault_serial
#print axioms N8.equiv_serial
#print axioms valid_bind
```

```sh
m=Silmaril.SSA.Refinement.NaturalOrder
make check CHECK_TARGETS="+$m.Thms +$m.Tests"
lake env leanchecker --fresh "$m.Tests"
```
