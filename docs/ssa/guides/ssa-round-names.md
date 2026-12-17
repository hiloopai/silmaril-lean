# Names that an SC pool round can reveal

**Neel Krishnaswami** designed *ssa-v2*, the pool semantics, the refinement
order on runs and the argument in `notes/concurrent/refinement.md` §4.15,
“Unif at the pool”, revision `8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
See the [source notice](../../../NOTICES/KrishnaswamiSSA/README.md).
The proofs, lock graph, repair construction and counterexample below are new
Silmaril work. The numbering here is **T4 of that argument**. The similarly
numbered obligations in `invariant-safety.md` §7.14 concern a different proof.

**A share need not stay with a live thread.** Even under full equivalence of
two rounds, one round can store a secret in a free lock, then place the whole
share of that lock inside another free lock. This can still be the case when
the outside first deposits the secret. We prove a stronger test for *who can
retrieve the secret* and give a way to restore a payload through such guards.

## Two different “before” statements

Import [`Silmaril.SSA.RoundNames.Thms`](../../../Silmaril/SSA/RoundNames/Thms.lean)
for all theorems in `SSA.Pool.RoundNames`. The narrow headers below also
work independently. A name occurs in a resource if it belongs to its nominal
support. A known name is reserved against fresh allocation. It need not occur
in the code or private resources.

| Result | Whose earlier action matters? | Conclusion |
| --- | --- | --- |
| (N) `no_first_deposit`, `apart_out` | The same pool, including all its descendants | A known name absent from the private start cannot leave in a deposit or an outbox result before the pool receives it. |
| Observable (NI) `standard_source` | The outside in the given history | If the refining target initially lacks the known name, every outside receipt on the source run requires an initial table payload or a strictly earlier outside deposit containing that name. |
| Potential disclosure `standard_access` | The outside up to the end of the given history | The same sources are necessary even if the observer has no moves left and the name could be retrieved only after several acquisitions or joins. |

For (N), [`Flow.Thms`](../../../Silmaril/SSA/RoundNames/Flow/Thms.lean)
strips the shared table with `own`. The support still bounds the trees of
all live threads, their parts, tokens, detached resources and outbox.
`apart_one` builds the initial bound from separate supports of the
tree, id, part and optional run token. `expose_step` covers every safe
native step, including fork. The bound grows only by newly made names and
the names in parts received by join, acquire or destroy. Stop, release
and newlock deposit parts. A continuation takes a result from the outbox.
`annotate_run` chooses one labelling for all legal prefixes of a native
run. Neither the number of forks nor the number of steps is bounded.

For (NI), the source tree **may** retain the name. The target starts
`Apart` from it. Starting from a named, fitting observer, the target
validity in `LeR` excludes faults, including use of a heap cell present
only in the frame. The two sides need not perform the same internal steps.

- [`Observation.Thms`](../../../Silmaril/SSA/RoundNames/Observation/Thms.lean)
  uses finite coverage of the [literal public history](ssa-pool-traces.md).
  `Supplied` counts an initial free or stopped **payload** or an earlier
  outside deposit. Knowledge, table keys and quiet changes of the
  observer's own heap do not by themselves count.
- [`Access.Thms`](../../../Silmaril/SSA/RoundNames/Access/Thms.lean)
  tests a possible disclosure even without a corresponding event in the
  history. `covers_access` needs only `CoversAt` at this start over all
  named observers with this initial part, and target validity. The
  [test observer](../../../Silmaril/Proofs/SSA/RoundNames/Access.lean)
  first follows moves that do not deposit the name. It can then acquire
  free locks or join stopped threads. A separate final state records a
  hit. Coverage would have to reproduce that state on the target, where
  (N) and table accounting preclude it. A fraction of a free lock
  suffices for this test. Destruction requires the whole share.
- Given no prior supply, `separated_lock` rules out both a direct outside
  share and every route to one through free locks. `separated_thread`
  rules out an outside handle for a stopped entry containing the name.

`standard_source` and `standard_access` use `Std.mach`. The
[disclosure client](../../../tests/ssa/RoundNames/Client.lean) instantiates
`leR_access` on `(Designated.SC.Std.model Nat).Mt`, the standard machine
of threads. Both discharge the support, persistence and no-invention laws.
The [run client](../../../tests/ssa/RoundNames/Flow.lean) derives a strict
earlier receipt for every deposit in one infinite run.

**Limit of the transfer argument.** The initial table may already contain
the name in an inaccessible payload. A public deposit may put it in a lock
that the source never opens. Both count as `Supplied`. Coverage matches
observations and can choose a different private schedule. These results do
not infer a particular earlier *source-thread receipt* from such a supply.
When both sources are absent, they exclude disclosure altogether.

## The two stand-in obligations

**(a) Frame compatibility.** In the standard heap, `SameLayout` fixes
the address domain and every token, including lock formulas and shares.
[`fits_env_iff`](../../../Silmaril/SSA/RoundNames/Repair/Thms.lean)
allows arbitrary heap value changes on that part. `fits_layout` permits
simultaneous value changes across all slots with the same table and slot
keys. These are fit results. A changed value may still affect the next
action or fail a lock invariant.

Krishnaswami’s [token and heap laws at `cd7d3314`](../ssa-v2/krishnaswami-tok-named.md)
give one way to meet this condition for a standard payload. Fix the
support of the formula it satisfies and the addresses it owns.

**(b) Repair of a locked payload.** `deposit_share` proves the actor
has a share immediately after newlock or release. `repair_iff` characterizes
acquire, quiet value change and release from a fitting state with a free
entry and equal payload layouts. The acting part must have a share and
the replacement must satisfy the formula. Ownership can change between
deposit and repair.

The [nested example](../../../Silmaril/SSA/RoundNames/Nested/Thms.lean)
makes the timing explicit. The two precise, equivariant lock formulas protect
a singleton heap at any value and the whole unheld share of the inner lock.

1. `hide x w` writes the remembered name `w` into `x`. It allocates
   lock `a` protecting the cell, then lock `b` protecting the share of `a`.
2. `Nested.counterexample` reaches this state with an empty outside
   history. Every slot except the payload of `b` lacks even a fraction of
   `a`. `Nested.at_disclosure` shows this remains true when an observer
   deposits its own disjoint cell containing `w` in a third lock.
3. The program destroys both locks and clears `x`. `Nested.equivalent`
   proves `EquivRet` with just clearing `x`, beside all admissible
   observers, using the existing newlock/destroy and heap overwrite laws.
   This refutes a live-share inference from the order even on the standard
   heap. The example begins at a round boundary with `w` known.

**A repair through guards.** In [`Guard.Thms`](../../../Silmaril/SSA/RoundNames/Guard/Thms.lean),
`Guards T b a` means that the free payload of `b` contains a share of
`a`. Given fit, `lockPath_iff` characterizes `LockPath` exactly by
graph reachability from a share in the acting part. Cycles are allowed.
`repair_path` opens guards, edits the payload and closes the guards in
reverse order. It proves native unmarked moves of a named editor with
fixed known set, no allocation, unchanged private pool and final acting
part, and every other table entry restored. New payload names must already
be available to the editor. The
[repair client](../../../tests/ssa/RoundNames/Repair.lean) proves fit,
refutes immediate repair, then restores the inner value using the outer key.

The actor still needs a starting share and a route. A join consumes a
handle, so it is included in the disclosure test but excluded from the
reversible construction. No result here gives a route for every round,
embeds the editor into an arbitrary prescribed script, or transports an
infinite marked execution. The counterexample refutes immediate ownership.
It does not refute `Unif`. The construction of all round scripts, (O)
and T5 remain outside this development.

## Reproduce the checks

From the repository root, with the pinned Lean toolchain, run

```sh
lake build --wfail +Silmaril.SSA.RoundNames.Thms
for f in tests/ssa/RoundNames/*.lean; do
  lake env lean -DautoImplicit=false -DwarningAsError=true "$f" || exit 1
done
lake env lean -DwarningAsError=true --run tests/ssa/krishnaswami/ClosureAudit.lean 0 RoundNames
git ls-files 'Silmaril/SSA/RoundNames/*.lean' 'Silmaril/Proofs/SSA/RoundNames/*.lean' |
  sed -e 's/\.lean$//' -e 's|/|.|g' |
  LEAN_NUM_THREADS=1 lake env xargs -I% env SILMARIL_REPLAY_MODULE=% lean tools/compiler-explorer/Replay.lean
```

The [audit](../../../tests/ssa/krishnaswami/ClosureAudit.lean) checks all
local declarations in both trees and their transitive axioms. Its argument
`0` counts ported source topics at the revision layout depth. This
development contains only original proofs and definitions. The
[kernel driver](../../../tools/compiler-explorer/Replay.lean) replays each
selected module over its compiled imports.
