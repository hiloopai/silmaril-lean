# When open-pool observations survive thread replacement and return

[**Neel Krishnaswami**][notice] defines the joint stuck observation in
*ssa-v2*, `notes/concurrent/refinement.md` §4.1, revision
`a2ebf544f396e3308a97fe978015623e04822480`. **One thread may be replaced
in a good pool (§4.2, P3). A tree below return also lies above it
(§4.5(ii)).** Both results hold for that observation. They require
different properties of a more general family of tests.

The [definitions][defs], [proofs][api] and [examples][examples] are
independent extensions of Krishnaswami's public pool calculus. They use
the frozen `Pool.LeSRev` and `GoodRev` domain, with `SafeDRev` on both
trees. The later proposal in §4.11 to use validity on runs changes the
domain and is outside these results. The [scheduler outcome guide][scheduler]
treats a separate question about closed runs.

## What the order compares

`SSA.Refinement.Observations.Order` retains all four clauses of
`ShowsLeS`. It compares completed configurations, environment states
reached, states reached before autonomous divergence and the possibility
of infinitely many marked environment moves. It adds inclusion of
`At` for each selected test, with exactly the same starts, resources,
names, stop postcondition and named environments. `empty_iff` recovers
the four-clause order. `Order.refl`, `trans` and `restrict` give
reflexivity on safe trees, transitivity and weakening by dropping tests.

`At` records an environment endpoint of a finite run. There must still
be a thread, possibly a child, and none may be at bottom. The test
reads the configuration and the proposition that **neither the pool nor
the environment can transition**. The final known names are hidden.
`dead` tests just this proposition. `byTable` also allows any predicate
of the shared table at such a state. Neither dead-state family detects
starvation while a transition is possible.

| Result | Sufficient condition on the tests |
| --- | --- |
| `Order.replace` | `Factors` lets each whole-pool test be evaluated on the first pool, by a test in the same family chosen for the fixed sibling. |
| `Order.return_rigid` | `Separates` detects every live, non-bottom, jointly disabled configuration and rejects every enabled singleton return. |

`dead_laws` and `table_laws` prove both conditions. They concern
predicates on states and make no assumption that runs can be matched.

## How the runs are matched

**P3.** The starting pool is good and known. The selected entry has the
given tree and part, the pool knows the required names and the token
permits the stop postcondition. The machine satisfies W1 for resources,
action persistence, equivariance and no invention. The formula
interpretation respects permutations. `Order.replace` concludes
`PoolOrder` with the replacement at the same id and part.

[The proof][replace] uses `split_simRev` and `merge_sim`. A transition
would transport along a `Sys.Sim`, so absence of transitions transports
backward. Moving a sibling's steps into the environment preserves the
joint transition relation. If the first pool is still live, match its
test beside that environment. Otherwise match its exact end. The sibling
is fixed by the environment endpoint in both cases. Merging can forget
names. The proof uses goodness of the replacement and compares known
name sets through their union before transferring the disabled flag.

**Return.** `Order.progress` excludes autonomous divergence after
*any* finite run and gives a pool step whenever a thread remains.
`halt_reach` switches off environment moves at that endpoint. A live
pool with no step would then pass a test that return cannot pass.
`Order.finish` extends every *steps-only* prefix to the exact
`Cfg.oneRet` by steps alone. With the environment halted from the
start, the ends clause forces the table, result, part, token and rest.

[The reverse order][rigid] needs W1 and equivariance of the machine and
formulas. It copies moves preceding the return, uses `finish` at the
resulting start, then uses `more_sim` for the suffix. The permutation
fixes the original known names. `reach_rename` undoes it on the whole
finite run, giving exact endpoints. `Sys.inf_of` preserves infinitely
many marked moves. This settles the renaming question in §4.5(ii).
There is no fairness premise or claim of termination under arbitrary
interference. These proofs do not address the separate bottom or
deterministic-tree claims in that section.

## Concrete checks

The [examples][examples] use Krishnaswami's `Machine.DetCounter` and
a formula denoting the empty resource.

- `temporary_equiv` creates and destroys a fresh lock before returning.
  `temporary_fresh` exhibits an end with the original empty table and
  an extra known name.
- `wait_dead` exhibits a named fitting start with a positive observation.
  Taking an already-held token has no outcome in any fitting frame.
  `strict` proves that this safe action is strictly below return with
  four clauses and loses that direction with `dead`. This example uses
  the possibility of an empty outcome set. It does not assume (I0).
- `obstruction` adds a test that reads the blocked continuation only
  when an outbox result is present. Standalone blocked takes cannot
  produce such a result. A finished sibling can supply it with no
  resources. This separating family fails both `Factors` and P3 in a
  known good pool. The first example below repairs that comparison.

## Reproduce

From the repository root, save the Lean block as `Client.lean` and run

```sh
lake --wfail build +Silmaril.SSA.Refinement.Observations.Examples.Thms
lake env lean -DwarningAsError=true Client.lean
lake env leanchecker --fresh Silmaril.SSA.Refinement.Observations.Examples.Thms
```

The printed dependencies are `propext`, `Classical.choice` and `Quot.sound`.

```lean
import Silmaril.SSA.Refinement.Observations.Examples.Thms

open SSA SSA.Pool SSA.Machine.DetCounter
open SSA.Refinement.Observations SSA.Refinement.Observations.Examples

-- Repair the failed replacement by retaining the joint dead-state test alone.
example : PoolOrder (mach ℕ) sem {dead} idle {0, 1} (withResult (wait ⊥))
    ((withResult (wait ⊥)).setThr 0 (wait (Tree.ret PUnit.unit)) owned) .unit := by
  obtain ⟨_, _, h, hk, hg, ht, _⟩ := obstruction
  have k := h.restrict (smaller := {dead}) (by simp)
  exact k.replace tok_w1 mach_persAct mach_equivariant mach_noInvent sem_equivariant
    dead_laws.1 (Finset.empty_subset _) ht hk hg (stopOk_empty _)

-- Recover the reverse order for the temporary lock.
example : Order (mach ℕ) sem {dead} (fun _ => ∅) ∅
    (Tree.ret PUnit.unit) temporary owned :=
  temporary_equiv.1.return_rigid tok_w1 mach_equivariant sem_equivariant dead_laws.2

#print axioms SSA.Refinement.Observations.Order.replace
#print axioms SSA.Refinement.Observations.Order.return_rigid
#print axioms SSA.Refinement.Observations.Examples.strict
#print axioms SSA.Refinement.Observations.Examples.obstruction
#print axioms SSA.Refinement.Observations.Examples.temporary_fresh
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[defs]: ../../../../Silmaril/SSA/Refinement/Observations/Defs.lean
[api]: ../../../../Silmaril/SSA/Refinement/Observations/Thms.lean
[examples]: ../../../../Silmaril/SSA/Refinement/Observations/Examples/Thms.lean
[replace]: ../../../../Silmaril/Proofs/SSA/Refinement/Observations/Replace.lean
[rigid]: ../../../../Silmaril/Proofs/SSA/Refinement/Observations/Rigidity.lean
[scheduler]: ../../guides/ssa-deadlock-outcomes.md
