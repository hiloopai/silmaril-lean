# When does a fault-free comparison preserve a run triple?

**With fixed posts, prove a triple for the upper program alone.**
If `c ≤ d` in Silmaril’s [five-observation SC order](no-fault.md),
any such triple for `d` also holds for `c`. This lets you use a
reordering law to validate a program even when you lack a
threadwise safety proof for it.

[Neel Krishnaswami][credit] defines `SC.Pool.LeR` in *ssa-v2*,
`notes/concurrent/refinement.md` §4.13 and
`lean/SSA/SC/Thread/PoolLeR.lean`, at
`d5ca712481f6f54b89943416941b24da8e0ed5d1`. The
[independent comparison][api] uses the four fields of his definition
in Silmaril’s existing indexed API.

## Same observations, different domains

Both orders compare completed pools, reachable observer states,
autonomous divergence, infinite marked interaction and joint
deadlock at the same observer endpoint. The first four tests form
`ShowsLeS`. The fifth is `ShowsStuckS`.

- **`NoFault.LeS`** requires support and absence of local faults at
  every reachable prefix on both sides.
- **Krishnaswami’s `LeR`** requires `ValidRuns` on both sides with
  any return allowed. Only the principal can return. At a live
  principal stop its part must satisfy the stop post. `LeRet`
  uses the empty stop post. The earlier four-clause `Pool.LeS`
  still uses threadwise safety.

The difference matters. A [child that returns instead of stopping](scheduler-adequacy.md#what-goes-wrong-if-a-child-returns)
can strand the annotated parent at a join. Two continuations then
agree on all five tests even though the erased scheduler reaches
them and distinguishes return from divergence. Both programs
are outside `LeR`.

| Given in `SSA.Refinement.RunOrder` | What the equivalence supplies |
| --- | --- |
| `on_valid` · a run triple on each side | Exactly the comparison in `NoFault.LeS` iff the two observation fields hold. The return posts may differ and depend on known names. |
| `fixed` · one upper triple, fixed return and stop posts | Exactly the lower triple and both observation fields iff `NoFault.LeS` holds. Take the universal return post to recover the fields of `LeR`. |
| `indexed` · one upper triple, W1 and an independent return post | In addition to `NoFault.LeS`, the necessary and sufficient condition is `NoFault.Stops` below. The stop post can depend on the names known. |

All three keep the same stop post on the two sides. The first two
need neither W1 nor equivariance of the machine. W1 says that
joining resources takes the union of their name supports.
`Outbox.Independent` tests the return post between reservations
that **both** contain the initial names and the names of the
returned value and part. `NoFault.Stops` tests the principal’s
part at a live stop against every larger reservation. Under W1
this agrees with the [current-reservation test](run-validity-bridge.md).

In Krishnaswami’s H3 (`LeR.validRuns`), W1 is required and the
lower stop guarantee is already in the order. His return-post
hypothesis tests more pairs of reservations. Only the **destination** must contain
the names of the returned value and part.
When starting with `NoFault.LeS`, [stop reflection](stop-transfer.md)
suffices under W1. Growth alone fails even for mutually refining
trees that leave identical resources. The observer can miss when
a private name became known.

## Exchange two forks

Keep the handle arguments of `r` in order. Check fault freedom of
`c` and give `d` a fixed post `Q`. The example transfers `Q` to
`c` and preserves its deadlock endpoints in `d`. Neither child
needs to terminate. Save this as `Client.lean`.

```lean
module

import Silmaril.SSA.Refinement.RunOrder.Thms
import Silmaril.SSA.Refinement.Reorder.ForkPair.Thms
import Silmaril.SSA.Refinement.Observations.Examples.Thms

open SSA SSA.Pool SSA.Refinement SSA.Machine.DetCounter
open SSA.Refinement.Observations.Examples
attribute [local instance] parts tokens

example (k m : Program) (r : ℕ → ℕ → Program) (D : Finset ℕ)
    (p : Part ℕ World PUnit) (Q : Set (PUnit × Part ℕ World PUnit)) :
    let c := forkN .unit .unit k fun a => forkN .unit .unit m fun b => r a b
    let d := forkN .unit .unit m fun b => forkN .unit .unit k fun a => r a b
    NoFault.Domain (mach ℕ) sem (fun _ => ∅) D c p →
    Pool.ValidRuns (mach ℕ) sem (fun _ => Q) (fun _ => ∅) D d p →
    Pool.ValidRuns (mach ℕ) sem (fun _ => Q) (fun _ => ∅) D c p ∧
      ShowsStuckS (mach ℕ) sem (fun _ => ∅) D c d p := by
  intro c d hc hd
  have e := Reorder.fork_fork tok_w1 mach_equivariant sem_equivariant hc (RunOrder.domain hd)
  obtain ⟨valid, _, dead⟩ := (RunOrder.fixed hd).mpr e.1
  exact ⟨valid, dead⟩

#print axioms RunOrder.fixed
```

```sh
m=Silmaril.SSA.Refinement.RunOrder.Thms
lake build --wfail +$m +Silmaril.SSA.Refinement.Reorder.ForkPair.Thms +Silmaril.SSA.Refinement.Observations.Examples.Thms
lake env lean -DwarningAsError=true Client.lean
lake env leanchecker --fresh "$m"
```

## Which laws can I reuse?

Krishnaswami proves R0, including replacement in two sound pools
and H3. R1–R8 in §4.13 describe further work. These independent
proofs address the following parts of that plan. Use the domain
test above after checking each law’s own hypotheses.

| Part of §4.13 | Public comparison |
| --- | --- |
| R1–R3, R8 | [Sequencing, loops and changes of loop state](context-order.md). The right-hand continuation and loop laws retain typing premises. The full forward change of loop state checks preservation of names. |
| R4–R5 | [Fork congruence](no-fault.md#what-changes-at-e62cbca4), [framing and forgetting names](structural-order.md). Framing uses the empty stop post. Forgetting checks support of both trees. |
| R6, R8 | [Typed equality](typed-endpoints.md) and [closed scheduler outcomes](scheduler-adequacy.md). I0 excludes defined actions with no outcome. |
| R7 | [Exchange forks or inline an immediate join](thread-order.md), [move local work across a fork](reorder.md) or [eliminate a private lock](no-fault.md#what-changes-at-e62cbca4). Inlining checks `Tree.ChildStops`. Local work moved across a fork needs its own totality proof. |

**One axiom must change.** [G4](open-lock.md#which-shares-restore-the-equations)
refutes both directions of exchanging two acquisitions when both
shares are partial. The fifth test therefore rules out the existing
`CLaw.acquireAcquire` as a general law. On the standard G4 parts,
one full share suffices for exchange. Eliminating an immediate
acquire and release requires a full share of that lock. The
corrected axiom table, the revised interface (O4) and congruences
with run triples in place of typing premises are separate goals.

## Other changes since 899e2461

Six commits change five of the 45 notes, add three Lean files and
modify three. The Git trees are `3ae685a9ee70ed1f1fb59a0ca04cdbf244781885`
for `lean/` and `817b87293fdfeea520f1aab700abb364834e7e7f` for `notes/`.

**SC nodes.** In `invariant-safety.md` §4 and `lean.md`, J7–J8
are now proofs in `PoolValidNode`. `ValidRuns.fold` takes one
unfolding of safety with run-valid successors and both posts
growing with knowledge. The stop rule needs growth only of the
stop post. If every run triple gave the converse unfolding,
coinduction would give threadwise safety, which
[N5](../krishnaswami-runs.md) refutes. The independent
[typed thread and lock rules](synchronization-899e2461.md)
use sequencing after an immediate return. For the ordinary
specification and observation cases of the proposed J9 see
[action contracts](interpreted-actions-2920f0f3.md).

**Atomic observations.** In `ra/cas.md` §8.2 and `ra/README.md`,
Krishnaswami’s `ObserveInst` proves fault freedom of two closed
programs. On exit, `obsAt` reads 7 beside a cell. `obsLock` reads
0 or 1 from the resource obtained by taking the lock and then
unlocks. Neither exit theorem promises a successful acquisition.
His `liftW` accepts arbitrary cell maps for a given heap.
Silmaril’s `liftHeap` requires empty cells in a witness. Both
give the same read because they have the same heap slice and
both satisfy [`NoCell`](mixed-safety.md#what-must-survive-cell-erasure).
The families themselves can differ.

[api]: ../../../../Silmaril/SSA/Refinement/RunOrder/Thms.lean
[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
