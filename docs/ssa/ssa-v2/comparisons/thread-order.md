# Exchanging consecutive SC forks

**Neel Krishnaswami**, [*ssa-v2*][notice],
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`,
`notes/concurrent/refinement.md` §§4.3, 4.12 (O3),
blob `041188afdbbe691886434d74f2f4a221e96da4f2`.

**Two consecutive forks with independent children commute.**
Keep each child’s precondition and stop formula with that child.
In the parent continuation, keep the handle arguments in their
original order. The [five-observation equality][api] permits
arbitrary interference and does not assume either child terminates.

| Result in `SSA.Refinement.Reorder` | Scope |
| --- | --- |
| `fork_fork` | W1, machine and formula equivariance, support and no reachable fault on either side for the empty stop post. The hypotheses impose no locality or totality condition. |
| `flip_order` | One direction for **any** extra tests that imply the joint system has no enabled transition. They can inspect the entire dead pool, including its outbox. Exchange the two children to get the converse. |

The proof adapts the start phase of Krishnaswami’s
[`lean/SSA/SC/Thread/PoolLawForkFork.lean`][old]. At the upper
pool, perform the first fork before checking the second split.
Absence of a reachable fault supplies the second split **there**.
Precision of the first child’s precondition identifies its part
across the two orders. The released simulation handles the
remaining phases, including intervening child and observer steps.

A fault-free, fitting pool with a live fork offer cannot be dead.
This excludes the first two phases, even when a fresh id was
reserved by renaming the lower pool. In the final phase, undo the
renaming to recover exactly the same pool and observer state. The
set of known names may differ. Krishnaswami’s X1 preserves deadlock
under that change. Compare the different premises for
[moving work across one fork][first].

## Reproduce

Save the block as `ForkPair.lean` outside the library.

```sh
make check CHECK_TARGETS=+Silmaril.SSA.Refinement.Reorder.ForkPair.Thms
lake env lean -DwarningAsError=true ForkPair.lean
lake env leanchecker --fresh Silmaril.SSA.Refinement.Reorder.ForkPair.Thms
```

```lean
module
import Silmaril.SSA.Refinement.Reorder.ForkPair.Thms
import Silmaril.SSA.Refinement.Observations.Examples.Thms

open SSA SSA.Pool SSA.Refinement SSA.Machine.DetCounter
open SSA.Refinement.Observations.Examples
attribute [local instance] parts tokens

example (k m : Program) (r : ℕ → ℕ → Program) (s : Finset ℕ)
    (p : Part ℕ World PUnit) :
    let l := forkN .unit .unit k fun a => forkN .unit .unit m fun b => r a b
    let u := forkN .unit .unit m fun b => forkN .unit .unit k fun a => r a b
    NoFault.Domain (mach ℕ) sem (fun _ => ∅) s l p →
    NoFault.Domain (mach ℕ) sem (fun _ => ∅) s u p →
    NoFault.Order (mach ℕ) sem Observations.byTable (fun _ => ∅) s l u p := by
  intro l u hl hu
  refine Reorder.flip_order tok_w1 mach_equivariant sem_equivariant ?_ hl hu
  rintro _ ⟨_, rfl⟩ _ _ test
  exact test.1

#print axioms Reorder.fork_fork
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/Refinement/Reorder/ForkPair/Thms.lean
[old]: ../../../../Silmaril/SSA/KrishnaswamiDec16/Thread/PoolLawForkFork/Thms.lean
[first]: reorder.md
