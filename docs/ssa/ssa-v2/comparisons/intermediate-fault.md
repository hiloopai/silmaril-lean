# A third thread can fault between two replacements

[**Neel Krishnaswami**][credit], *ssa-v2*, revision
`1df3cb17934d33043540b19d20eeca6dc938c1b3`,
`notes/concurrent/refinement.md` §4.11 (two replacements and the union
of two pool readings). Krishnaswami gives the argument and proves the
[SC pool laws][laws] in `lean/SSA/SC/Thread/PoolFork.lean` and
`PoolUnion.lean`. These two files are unchanged from the public
`00732838` release. Silmaril supplies the [concrete model][defs],
[proofs][proofs] and [public theorems][api] below.

**Validity of the two selected threads does not imply soundness of the
intermediate pool when another thread is live.** The example also proves
the promised inclusion of observations for the final pool. It refutes
the inference of a premise and leaves the replacement laws intact.

## The schedule

The shared action model has one exclusive token. Spending requires the
token and can either keep it or discard it. Skipping leaves the state
unchanged. The handle's formula permits the child to deposit either
`owned` or `emp` on stopping. Its run token is separate from the
spendable token.

| Thread and initial resource | Original | After first replacement | After both |
|---|---|---|---|
| 1, child with `owned` and run token | stop | spend, stop | spend, stop |
| 2, returning thread with `emp` | return | return | skip, return |
| 0, receiver with handle for 1 | join 1, spend, return | unchanged | unchanged |

The observer is still with empty resources. Initially all three threads
are live and the outbox is empty. In **every** original run, a stopped
entry for 1 contains `owned`. Thus 0 always has the token if its join
completes. One run returns both results.

In the middle pool, schedule **1, 1, 0**. Thread 1 discards the token
and legally deposits `emp`. Thread 0 joins and is now at an undefined
spend. This is both a local fault and a fault on the whole resource.
The fault is at the reached state, after three legal steps. No fairness
assumption, fresh names or observer moves are needed.

## Which hypotheses fail?

Use `SSA.Refinement.IntermediateFault`. For the [two-replacement
theorems][fork], take `t₁ = 1`, `t₂ = 2` and `s₁ = s₂ = D = names`.

| Claim | Public evidence |
|---|---|
| The model and initial pool satisfy the structural premises. | `w1`, `localAct`, `persAct`, `equivariant`, `noInvent`, `sem_equivariant`, `entries`, `known`, `permits`, `live`. `act_iff` gives all action outcomes. |
| Both orders hold even with nodewise safety on the selected threads. The new child and the old returning thread are valid on runs. | `child_le`, `return_le` give `LeSRev`, including `.shows` and support via `.safe'.supports`. `child_valid`, `return_valid` give `ValidRuns`. |
| The original is sound and can finish. The middle fits and is initially fault-free, but violates the intermediate `Sound` premise of `ShowsLeS.poolLe₂`. | `original_sound`, `original_deposit`, `original_ends`, `middle_ok`, `middle_steps`, `middle_deposit`, `middle_reaches`, `receiver_fault`, `exposed_fault`, `middle_not_sound`. |
| The rules that derive intermediate soundness have different premises. | `original_not_two` excludes `ShowsLeS.poolLe₂_valid`. `original_not_good` excludes `LeSRev.poolLe₂_via_shows`. `receiver_not_valid` rules out validity of 0 with empty stop post and **any** return post. |
| The target reproduces the observations and also admits the bad run. | `replay`, `pool_le`, `target_not_sound`. `obstruction` collects the main conclusions. |

After the empty deposit only 0 and 2 remain. If 0 were valid,
Krishnaswami's `ValidRuns.sound_two` would now apply and forbid the
exhibited fault. This explains why soundness in the original pool
cannot certify the receiver in every fitting environment.

In the other branch, 2 skips and 1 keeps the token. These two steps
restore the exact original state. Prefixing them preserves complete
ends, finite coverage, divergence at a position and infinite marked
interaction, the four clauses of `PoolLe`. See also
[transfer of stop guarantees](stop-transfer.md) for the direction of
inclusion of possible deposits.

## Reproduce

Save this public import as `Client.lean`.

```lean
module

import Silmaril.SSA.Refinement.IntermediateFault.Thms

open SSA SSA.Pool SSA.Refinement.IntermediateFault SepAlg
open scoped ProdAlg
attribute [local instance] tokens parts

-- The replacement admits a reachable deposit excluded by every source run.
example : ¬ (sys machine sem idle).Reach (names, original, .unit)
    (names, deposit discarded emp, .unit) :=
  fun r => owned_ne_emp (original_deposit r middle_deposit.2).symm

-- No immediate fault, yet there is a reachable whole-pool fault.
example : ¬ LFault machine sem names middle ∧
    ∃ σ, (sys machine sem idle).Reach (names, middle, .unit) (names, σ, .unit) ∧
      Fault machine sem σ emp :=
  ⟨middle_ok.nofault, exposed, middle_reaches, exposed_fault⟩

-- Even the target that can fault reproduces the same complete outbox.
example : ∃ σ, Ends machine sem idle names original .unit σ .unit ∧
    Ends machine sem idle names target .unit σ .unit := by
  obtain ⟨σ, he, _⟩ := original_ends
  exact ⟨σ, he, pool_le.ends _ _ he⟩

#print axioms obstruction
#print axioms child_le
#print axioms receiver_not_valid
#print axioms exposed_fault
```

```sh
topic=Silmaril.SSA.Refinement.IntermediateFault.Thms
make check CHECK_TARGETS="+$topic"
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
lake env leanchecker --fresh "$topic"
```

Each axiom query reports only `propext`, `Classical.choice` and `Quot.sound`.

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[laws]: ../krishnaswami-pool-laws.md
[fork]: ../../../../Silmaril/SSA/KrishnaswamiPoolLaws/Thread/PoolFork/Thms.lean
[defs]: ../../../../Silmaril/SSA/Refinement/IntermediateFault/Defs.lean
[api]: ../../../../Silmaril/SSA/Refinement/IntermediateFault/Thms.lean
[proofs]: ../../../../Silmaril/Proofs/SSA/Refinement/IntermediateFault
