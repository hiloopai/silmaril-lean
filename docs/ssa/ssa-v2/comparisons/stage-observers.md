# Which observers still need a proof of marked loop transfer?

It suffices to test observers that never collect a result, on inputs for
which the loop can mark infinitely often but **no finite unfolding with
bottom at the next feedback can do so**. Every marked suffix in this
remaining case needs further steps of the principal thread.

[**Neel Krishnaswami**][credit] poses the concurrent uniformity problem
in *ssa-v2*, `notes/concurrent/refinement.md` §4.15 at
`b8884ccbb1015da71537e83bd9d5c1c0ff11c642`. His [F0 theorem][f0]
handles finite departure of the principal. The reduction below is
independent Silmaril work. It uses his [finite round comparisons][runs],
F0 prefix construction and [resumption simulations][resume]. The
proof for other threads adapts the two non-return cases of his
`resume_split_sound`.

## The reduced test

Fix the source and public bodies `c` and `b`, feedback map `τ`, input
`a`, part `p`, table, principal ID and optional run token. Use the
following hypotheses.

- [`UnifHypR`][hyp] gives W1, persistence, equivariance, no invention
  of names, permutation stability of formula satisfaction, monotone
  invariants and validity of both bodies on runs. The bodies and map
  have support bounded by `sd`. The map preserves invariant membership.
- [`StageForward.Compare`][compare] requires the mapped source body to
  refine the public body in `LeRet` at every supported invariant
  input and part, for every reservation containing `sd`.
- Fix `sd ⊆ D ⊆ K`. The input is supported at `D` and `(a, p) ∈ J D`.
  Test observer states with a named `Start` at `K` and a fitting
  singleton. The source runs `Tree.dagger c a`, the public thread
  `Tree.dagger b (τ a)`.

[`infs_iff_noncollecting`][reduction] equates two **universally
quantified** tests of the implication from source `Infs` to public
`Infs`. The first tests all such observers. The second adds the
following [conditions][defs].

| Condition | What Lean tests |
| --- | --- |
| `Noncollecting E` | No external move has a `.cont` label. Table interactions and marked quiet moves remain available. |
| `NeedsPrincipal` | From no reachable state can the scheduler omit the principal's steps and still obtain infinitely many marks. All observer moves and all steps by other threads remain available. |
| `¬ MarksAtCutoff` | For every width including zero, `Tree.cutOff c (fun _ => ⊥) n a` admits no infinite sequence of marks beside this same observer. |

The last condition implies the second under the start, validity and
support hypotheses. The theorem exposes both for use in a proof of the
reduced test. It requires neither `KeepsNames` nor a scheduling
fairness assumption.

## Why the test suffices

1. [`marksAtCutoff_iff`][finite] shows that one successful bottom
   cutoff is equivalent to success at every sufficiently large width
   for **every** feedback continuation. Extending a thread tree at
   bottom preserves the possibility of infinite marks. Substituting
   the public continuation and applying Krishnaswami's
   `LeRet.unif_cutOff_runs` proves `infs_of_cutoff`.
2. [`cutoff_of_peers`][peers] gives that same uniform threshold from
   a finite prefix followed by a marked suffix on which the principal
   need never step. The prefix unfolds finitely many rounds. Validity
   prevents a peer from returning a round result, so the suffix can
   run with the feedback continuation replaced by bottom. Previously
   created children can keep running.
3. [`peers_of_absent`][restriction] covers departure because the ID
   stays reserved. If no cutoff succeeds, the principal must be active
   at every reachable state with a marked suffix. Validity permits
   only that thread's results, and a fitting active thread has none
   pending. Thus [`infs_iff_withoutCollection`][reduction] permits
   deletion of all external collections for this source and observer.
   Restoring moves always preserves possible marks. Consequently
   `restrict_failure` carries any failure to the restricted observer
   with the same start data.

## What this changes for the stage argument

Whenever deleting collections loses infinite marks on a valid run,
[`departure_of_collection`][waiting] gives an F0 witness. For a
[waiting observer][demand], a first mark already requires a
collection. `infs_of_waiting` applies F0 with just this waiting
condition and the body and start hypotheses above.
At a reachable [reader boundary][reader], `waiting_boundary` uses
the stronger liberal waiting condition, locality, named tokens and
a named observer. It proves external infinite marks **and**
failure of the reader's universal `BatchProgress` premise.

[`loop_inf`][launch] combines the reduced test with
[StageForward][forward]. It also needs the source names-post invariant,
its permanent support and `BackHyp` for the identity result map.
Filter the external observer first. At reachable public reader
boundaries, test the original loop beside the **liberal observer built
over that filter**. If the filtered source marks infinitely, needs
the principal and has no successful bottom cutoff, the caller must
supply `Launch` at arbitrarily large positive widths at boundaries
whose liberal source also needs the principal and has no successful
bottom cutoff. Internal collection by the stage machinery remains
possible. A bottom cutoff and a gated lazy batch use different
continuations and observers.

Existence of these launches in general remains open here. The
reduction proves neither unrestricted uniformity nor transfer of
step-only divergence. It does not identify Silmaril's premises with
the [stage predicates reported at the pin][link].

## Heap checks

- [Return][erase] checks that deleting collection can lose infinite
  marks. A two-round input loses name 1 under the map, yet the public
  loop marks and batch progress fails.
- [Fork][fork] keeps the principal active while a child stops and
  the observer can keep marking without the principal.
- [One lock][budget] needs further principal steps after every prefix.
  Packing the program in [one body][one] makes every positive cutoff
  succeed. At the [original feedback boundaries][none], no bottom
  cutoff succeeds.
- [Tagged lock][tag] checks every reduced-test hypothesis together.
  The source carries name 3 through feedback. Projection erases it
  outside the permanent set `{0, 1, 2}`. Here the complete loop trees
  are equal by Krishnaswami's `Tree.dagger_unif`. Both mark infinitely
  often, so this is an inhabited test case and supplies no failure of
  uniformity.

## Reproduce

```lean
module
import Silmaril.SSA.StageObservers.Thms

open SSA.Pool SSA.Pool.StageObservers

example {𝔸 W Fml Y : Type} (E : Env 𝔸 W Fml Y) :
    Noncollecting (withoutCollection E) := noncollecting_withoutCollection

#check infs_iff_noncollecting
#check waiting_boundary
#check loop_inf
```

Run the [clients][client], transitive axiom and ownership audit,
and fresh kernel replay from the repository root.

```sh
bash tests/ssa/stage-observers/check.sh
node tests/ssa/krishnaswami/check_docs.cjs
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[f0]: ../krishnaswami-unif-left.md
[runs]: krishnaswami-unif-runs.md
[resume]: ../../../../Silmaril/SSA/KrishnaswamiRuns/Thread/PoolResume/Thms.lean
[hyp]: ../../../../Silmaril/SSA/KrishnaswamiUnifRuns/Thread/PoolUnifRuns/Defs.lean
[compare]: ../../../../Silmaril/SSA/StageForward/Defs.lean
[defs]: ../../../../Silmaril/SSA/StageObservers/Defs.lean
[reduction]: ../../../../Silmaril/SSA/StageObservers/Reduction/Thms.lean
[restriction]: ../../../../Silmaril/SSA/StageObservers/Restriction/Thms.lean
[finite]: ../../../../Silmaril/SSA/StageObservers/Finite/Thms.lean
[peers]: ../../../../Silmaril/SSA/StageObservers/Cutoff/Thms.lean
[waiting]: ../../../../Silmaril/SSA/StageObservers/Waiting/Thms.lean
[launch]: ../../../../Silmaril/SSA/StageObservers/Reader/Thms.lean
[demand]: stage-demand.md
[reader]: stage-reader.md
[forward]: stage-forward.md
[link]: stage-link.md#status-of-the-full-argument-at-the-pin
[budget]: lock-budget.md
[erase]: ../../../../tests/ssa/stage-observers/Erasure.lean
[fork]: ../../../../tests/ssa/stage-observers/Fork.lean
[one]: ../../../../tests/ssa/stage-observers/Singleton.lean
[none]: ../../../../tests/ssa/stage-observers/Unbounded.lean
[tag]: ../../../../tests/ssa/stage-observers/Residual.lean
[client]: ../../../../tests/ssa/stage-observers/Replay.lean
