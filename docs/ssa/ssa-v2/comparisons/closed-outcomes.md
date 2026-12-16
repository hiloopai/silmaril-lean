# Closed scheduler outcomes

**Neel Krishnaswami**, *ssa-v2*, revision
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`,
`notes/concurrent/theorems.md` P5–P6 and
`notes/concurrent/refinement.md` §§4.1, 4.6, 4.11–4.12.
[Attribution and license][credit] · [Public run theorems](../krishnaswami-runs.md)

For a closed SC program, a **joint deadlock** is a reachable nonempty pool
with no thread at bottom and no possible transition beside the still
observer. The scheduler can also block by selecting a base action with a
defined, empty set of outcomes. Another thread might still be able to step.
Both observations are existential. No fairness condition is imposed.

## What transfers

The namespace is `SSA.Refinement.ClosedOutcomes`. Its [`observed`][defs]
is the existing `DeadlockOutcomes.outcomes` of the scheduled tree. Fault,
exit with a nominal result, divergence and blocking are separate tags.
The no-fault proofs below make fault masking immaterial.

| Claim | Public result and hypotheses |
| --- | --- |
| P5, exact exits and divergence | [`Related.exits`, `.divergence`][runs] use equivariance and the run invariant. Exits keep the private binders. `.ends` additionally uses `NoInvent` and initial support of the whole to recover binders from the final value and state. Divergence includes bottom and infinite steps. |
| P5, blocking | [`Related.blocked_iff`][blocking] identifies scheduler blocking with `Pool.StuckAt` **or** `ReachesEmpty` at a fitting whole. Joint deadlock always suffices. `blocked_iff_stuckAt` uses I0 (no `some ∅`) to drop the second disjunct. I0 permits `none`, a fault. |
| P6, exact condition | [`subset_iff`][api] uses the two initial invariants, equivariance, `NoInvent`, support of the whole and preservation of ends, divergence and joint deadlock at this one start. Full inclusion holds iff reaching an empty action below implies joint deadlock **or** a reachable empty action above. The upper run need not match the lower state. |
| P6, every frame | [`outcomes_subset`, `outcomes_eq`, `of_safe_order`][api] give fault exclusion and inclusion or equality from the five observations, equivariance, `NoInvent`, W1 and I0. For `NoFault.LeS` only the upper tree needs a separate run-validity proof. For the safety-based order no such proof is needed. |

The frame corollaries start with `(h, emp)` and any `Join h f w`.
They enlarge the known set internally. Validity allows an arbitrary indexed
return post and uses the empty main stop post. In particular, only the main
thread may return. [Fixed-post transfer](stop-transfer.md) supplies this
guarantee below after weakening the upper return post to the universal set.
Bare local fault freedom does not include the outbox guarantee.
For a program with holes apply P6 **after** proving the five-clause comparison
of the filled trees. These theorems do not supply that congruence.

## Reusing the simulation

Silmaril adapted Krishnaswami’s SC `Thread/PoolClosed3–6` proofs and
the public [blocking bridge][bridge]. The new [invariant][invariant]
keeps `Corr`, a fitting whole and the original indexed `OkAt` along
continuations in the fixed frame. Only scheduler names are permuted.
[Local permission](localoutcomes.md) and Krishnaswami’s `PoolTrich`
realize each supplied action outcome fresh for the known names.

- [`Related.init_corr`][init] needs just support of the tree and membership of the main id in the known set. It does not use W1.
- [`Related.init`, `.of_step`][init] start from validity and advance on a supplied pool step given the successor correspondence and whole.
- [`Related.backward_step`][back] constructs the successor. A return or child stop can be silent and strictly decreases the live count.
- [`Related.forward`][forward] allows a join to retire its child first. The blocking proof retires ended threads before checking waits. It tracks the root so an empty completed pool cannot count as a deadlock.
- [`not_faults`][runs] needs only equivariance, W1, run validity and the framed join.

## Run a client

Save as `Client.lean` in the public checkout.

```lean
import Silmaril.SSA.Refinement.ClosedOutcomes.Thms
import Silmaril.SSA.Refinement.Observations.Examples.Thms

open SSA SSA.Pool SSA.Refinement SSA.SepAlg
open ClosedOutcomes Machine.DetCounter Observations.Examples
open scoped ProdAlg

local instance : SepAlg (SSA.Part ℕ World PUnit) :=
  (inferInstance : NomSepAlg ℕ (SSA.Part ℕ World PUnit)).toSepAlg

-- The sole thread tries to take a token it already holds.
example : .deadlock ∈ observed (mach ℕ) (wait (Tree.ret PUnit.unit)) .held := by
  have v := Machine.SafeDRev.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
    strict.1.safe
  obtain ⟨hs, _, stuck⟩ := wait_dead (d := Tree.ret PUnit.unit)
  have hr := Related.init tok_w1 v (Finset.empty_subset _) hs (fitsAt_closed (join_emp owned))
  exact (Related.blocked_iff mach_equivariant hr).mpr
    (.inl (OpenLock.Correspondence.stuckAt_iff.mp stuck))

#check Related.init_corr
#check Related.of_step
#check Related.backward_step
#print axioms not_faults
#print axioms blocked_iff_stuckAt
#print axioms subset_iff
#print axioms outcomes_eq
```

```sh
topic=Silmaril.SSA.Refinement.ClosedOutcomes.Thms
make check CHECK_TARGETS="+$topic +Silmaril.SSA.Refinement.Observations.Examples.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
lake env leanchecker --fresh "$topic"
```

The four queries report only `propext`, `Classical.choice` and `Quot.sound`.

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/Refinement/ClosedOutcomes/Thms.lean
[defs]: ../../../../Silmaril/SSA/Refinement/ClosedOutcomes/Defs.lean
[runs]: ../../../../Silmaril/SSA/Refinement/ClosedOutcomes/Runs.lean
[blocking]: ../../../../Silmaril/SSA/Refinement/ClosedOutcomes/Blocking.lean
[invariant]: ../../../../Silmaril/SSA/Refinement/ClosedOutcomes/Simulation/Defs.lean
[init]: ../../../../Silmaril/SSA/Refinement/ClosedOutcomes/Simulation/Invariant.lean
[back]: ../../../../Silmaril/SSA/Refinement/ClosedOutcomes/Simulation/Backward.lean
[forward]: ../../../../Silmaril/SSA/Refinement/ClosedOutcomes/Simulation/Thms.lean
[bridge]: ../../../../Silmaril/SSA/DeadlockOutcomes/Open/Thms.lean
