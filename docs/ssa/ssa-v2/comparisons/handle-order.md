# Reordering joins and detaches in an open SC pool

**Neel Krishnaswami**, [*ssa-v2*][notice], revision
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`,
`notes/concurrent/equations.md` §4.12 and
`notes/concurrent/refinement.md` §§4.3, 4.11–12 (O3,
blob `041188afdbbe691886434d74f2f4a221e96da4f2`).

**Two consecutive joins commute. Detach commutes with each of the
seven thread or lock operations that can continue.** Both directions
preserve the [five SC observations][domain], including joint deadlock
at the same observer state. Neither child needs to finish.

| Law in [`SSA.Refinement.Reorder`][api] | What moves |
| --- | --- |
| `join_join` | Join handles `a` and `b` in either order before a common continuation. |
| `detach_past` | Move detach across join, another detach, newlock, acquire, release or destroy. Keep the reply of the other node. |
| `detach_fork` | Move detach into the parent of a fork. Keep the child and the parent's fresh handle. |

Each theorem assumes W1 (supports combine by union), equivariance of
the machine and formula interpretation, and `NoFault.Domain` for
both orders at the same part and stop post. The stop post may depend
on known names. The domain checks support and all reachable local
faults at every admissible named and fitting start. In particular,
detach needs a handle whose formula admits **only empty parts**.
The laws impose no fairness, totality or action-persistence premise.
They do not exchange detach with a base action or stop.

## Why the waits match

The proofs reuse Krishnaswami's [indexed join simulation][jj] and
adapt his [detach][db] and [fork][df] simulations. The released
equations use threadwise safety and four observations. These three
source files in `lean/SSA/SC/Thread/` are unchanged in
`c729ccfaccd36f9ecb1d108e24c2f3fc93bc5303` (§4.13, R7).

- Before either join, run the simulation in reverse. With a dead
  target, observer moves are impossible. Each unmatched pool step
  strictly decreases the index. [Finite descent][descent] therefore
  reaches a live dead pool without changing the observer.
- After consuming a handle, a thread waiting at the next node would
  also [wait with the entry restored][behind]. The deleted entry
  cannot explain a join wait. The lock table did not change. An
  observer move with the entry restored would induce a move without
  it. The dead endpoints need not have identical thread tables.
- Detach is enabled in a fitting, fault-free pool. Perform it to
  check the resources of the next node. [Removing the handle][unframe]
  uses precision from the lock table for release. At fork, precision
  of the child precondition identifies the same child part in both
  orders. A pending fork or detach rules out joint deadlock.

For region denotations, see [all fifteen thread and lock axioms](thread-axioms.md).
For trees, see [the other fork laws][fork], [local regions][local] and [the lock
equations and their counterexamples][locks]. For the run-valid order,
use [`RunOrder.on_valid`][runs] on each direction or transfer a fixed
post from one side as below.

## Reproduce

Save the following as `Client.lean` outside the library.

```sh
m=Silmaril.SSA.Refinement.Reorder.Handles.Thms
make check CHECK_TARGETS="+$m"
lake --wfail build +Silmaril.SSA.Refinement.RunOrder.Thms +Silmaril.SSA.Refinement.Observations.Examples.Thms
lake env lean -DwarningAsError=true Client.lean
lake env leanchecker --fresh "$m"
```

```lean
module

import Silmaril.SSA.Refinement.Reorder.Handles.Thms
import Silmaril.SSA.Refinement.RunOrder.Thms
import Silmaril.SSA.Refinement.Observations.Examples.Thms

open SSA SSA.Pool SSA.Refinement SSA.Machine.DetCounter
open SSA.Refinement.Observations.Examples
attribute [local instance] parts tokens

example (r : Program) (a b : ℕ) (D : Finset ℕ) (p : Part ℕ World PUnit)
    (Q : Set (PUnit × Part ℕ World PUnit)) :
    let x := joinN a (joinN b r)
    let y := joinN b (joinN a r)
    NoFault.Domain (mach ℕ) sem (fun _ => ∅) D x p →
    ValidRuns (mach ℕ) sem (fun _ => Q) (fun _ => ∅) D y p →
    ValidRuns (mach ℕ) sem (fun _ => Q) (fun _ => ∅) D x p ∧
      ShowsStuckS (mach ℕ) sem (fun _ => ∅) D x y p := by
  intro x y hx hy
  have e := Reorder.join_join tok_w1 mach_equivariant sem_equivariant hx (RunOrder.domain hy)
  obtain ⟨valid, _, dead⟩ := (RunOrder.fixed hy).mpr e.1
  exact ⟨valid, dead⟩

example (r : Program) (a ℓ : ℕ) (D : Finset ℕ) (p : Part ℕ World PUnit) :
    let x := detachN a (acquireN ℓ r)
    let y := acquireN ℓ (detachN a r)
    NoFault.Domain (mach ℕ) sem (fun _ => ∅) D x p →
    NoFault.Domain (mach ℕ) sem (fun _ => ∅) D y p →
    NoFault.EquivS (mach ℕ) sem (fun _ => ∅) D x y p := by
  intro x y hx hy
  exact Reorder.detach_past (k := .acquire) tok_w1 mach_equivariant sem_equivariant
    (by simp) (by simp) hx hy

#print axioms Reorder.join_join
#print axioms Reorder.detach_past
#print axioms Reorder.detach_fork
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/Refinement/Reorder/Handles/Thms.lean
[jj]: ../../../../Silmaril/SSA/KrishnaswamiExtensions/Thread/PoolLawJoin/Thms.lean
[db]: ../../../../Silmaril/SSA/KrishnaswamiRevised/Thread/PoolLawDetach/Thms.lean
[df]: ../../../../Silmaril/SSA/KrishnaswamiDec16/Thread/PoolLawDetachFork/Thms.lean
[descent]: ../../../../Silmaril/Proofs/SSA/Refinement/Reorder/Normalize.lean
[behind]: ../../../../Silmaril/Proofs/SSA/Refinement/Reorder/BehindWait.lean
[unframe]: ../../../../Silmaril/Proofs/SSA/Refinement/Reorder/HandleFrame.lean
[domain]: no-fault.md
[fork]: thread-order.md
[local]: reorder.md
[locks]: open-lock.md
[runs]: run-order-d5ca7124.md
