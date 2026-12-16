# Local faults and outcomes of a pool thread

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.1,
4.11 and `notes/concurrent/invariant-safety.md` §3.2, revision
`a2ebf544f396e3308a97fe978015623e04822480`. See the [source notice][notice].
Krishnaswami proposed the local fault test and argument (T). The
[definitions][defs], [theorems][api] and [examples][tests] here are new
Silmaril work on his unchanged [pool rules][rules]. The table and slot
proofs adapt his [closed-pool arguments][closed].

**In a fitting pool, a live thread away from bottom either faults locally,
waits without a step, or can step.** The last two cases require absence
of a local fault. For a model action in that domain, **every** outcome
on the whole state can be taken, with bound names avoiding any given
finite set. A local fault is a diagnosis. It can coexist with a step.

## What counts as a fault?

In `SSA.Pool.LocalOutcomes`, `ActionFault M D a h` tests action `a`
on owned resource `h`. A witness is a compatible frame `g` such that
on the combined state the action is undefined, or a fresh outcome
cannot be split to give back `g`. The frame can differ from the actual
rest of the pool. Absence of fault gives exactly the frame condition
of [`SafeDF.base`][safe], without its continuation obligation.

| Claim | Lean evidence and hypotheses |
| --- | --- |
| Replace the old action test (§4.11) | `threadFault_node`, `localFault_iff`. For a fitting pool the old `Fault` implies `LocalFault`. Only a model action can add faults. Among the thread operations only stop consults the run token. |
| Safety excludes faults (§3.2) | `safeDF_not_actionFault`, `goodQ_not_localFault`, `run_not_localFault`, `reach_not_localFault`. The [revised safety rule][safeRev] has the same action clause. Use `safeDFRev_not_actionFault`, `goodQRev_not_localFault` and `reachRev_not_localFault` for that domain. |
| Test the part alone (§3.2) | `actionFault_iff_of_pers` uses `PersAct a` and `supp a ⊆ D`. With W1, support of a join equals the union of supports. Then `actionFault_iff_empty` removes dependence on `D` and `actionFault_iff_of_w1_pers` needs no support bound on `a`. |

## What (T) guarantees

- **Model actions.** `base_step_iff` characterizes the raw transition
  even in a faulty pool. The other slots must retain their resource.
  `base_step` proves this for **each specified** `ActStep` fresh for
  `D` when the acting part passes the local test. `base_eStep` gives
  the corresponding open-system step, exact learned names, and fitting
  successor. `fresh_outcome` and `base_outcomes` cover every member
  of the outcome set. They choose a representative of the same `Res`
  class, trim unused binders and avoid the prior whole, `D` and any
  additional finite set. No equivariance, persistence or W1 is needed.
- **Thread operations.** `fork_step` and `newlock_step` take any
  permitted split and any name satisfying the respective table and
  freshness tests. `canStep_iff` covers every head, including return
  and both stop rules. `trichotomy` requires only fit, a live slot and
  a tree distinct from bottom. `at_bottom` proves that a thread at
  bottom neither faults, waits nor steps.
- **Waiting.** `NodeWaits` tests a held lock at acquire, a running
  thread at join or a defined, empty outcome set on the whole.
  `step_not_waits` excludes even raw steps by that thread.
  `waits_iff_of_progress` removes the third case under I0.
- **Dead states (§4.1).** For a fitting pool free of local faults and
  bottom, `no_eStep_iff` characterizes absence of internal steps by all
  live threads waiting. `disabled_iff` additionally requires absence
  of **both marked and unmarked** environment moves. The stuck
  observation also requires a live thread, since an empty pool
  satisfies the universal waiting condition.

These are one-step results and safety consequences along runs. They
impose no fairness or scheduling policy, leave the transition relation
intact and do not prove thread replacement on the proposed domain of
run validity.

## Check the boundaries

In the [examples][tests], thread zero owns nothing and the environment
owns cell 1. `test_fits` and `test_live` verify fit and absence of bottom.

| Example | Result |
| --- | --- |
| `free_peer` | A free on the whole has an outcome. The old test reports no fault, yet the thread cannot step or wait. The local test detects loss of the frame. |
| `read_peer` | Every read outcome preserves the actual frame and the thread can read its value. The empty frame exposes a local fault. This separates the tests at one node of the §4.11 example. |
| `fresh_alloc`, `both_replies` | Allocation binds a fresh name and preserves fit. Each Boolean choice has a step with its own reply. |
| `blocked_waits` | With an always-defined, zero-outcome machine, the thread waits without faulting. |

Build and replay the example root, which imports the theorem header.

```sh
lake build --wfail +Silmaril.SSA.Refinement.LocalOutcomes.Examples.Thms
lake env leanchecker --fresh Silmaril.SSA.Refinement.LocalOutcomes.Examples.Thms
```

Save the following as `Example.lean` and run
`lake env lean -DwarningAsError=true Example.lean`. For the
[transitive axiom audit](../checks.md#checking-a-silmaril-checkout),
select both `Silmaril.SSA.Refinement.LocalOutcomes` and
`Silmaril.Proofs.SSA.Refinement.LocalOutcomes`.

```lean
module
public import Silmaril.SSA.Refinement.LocalOutcomes.Examples.Thms

open SSA SSA.Pool SSA.Pool.LocalOutcomes SSA.Pool.LocalOutcomes.Examples

example (D : Finset ℕ) :
    LocalFault (heapMachine ℕ) sem D (test read) ∧
      CanStep (heapMachine ℕ) sem D (test read) peer 0 := by
  obtain ⟨_, fault, _, _, step⟩ := read_peer D
  exact ⟨fault, ∅, _, _, step, Finset.disjoint_empty_left D⟩

#print axioms SSA.Pool.LocalOutcomes.base_outcomes
#print axioms SSA.Pool.LocalOutcomes.trichotomy
#print axioms SSA.Pool.LocalOutcomes.disabled_iff
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[defs]: ../../../../Silmaril/SSA/Refinement/LocalOutcomes/Defs.lean
[api]: ../../../../Silmaril/SSA/Refinement/LocalOutcomes/Thms.lean
[tests]: ../../../../Silmaril/SSA/Refinement/LocalOutcomes/Examples/Thms.lean
[rules]: ../../../../Silmaril/SSA/Krishnaswami/Thread/PoolParts/Defs.lean
[closed]: ../../../../Silmaril/SSA/Krishnaswami/Thread/PoolClosed/Thms.lean
[safe]: ../../../../Silmaril/SSA/Krishnaswami/Thread/Parts/Defs.lean
[safeRev]: ../../../../Silmaril/SSA/KrishnaswamiRevised/Thread/Parts/Defs.lean
