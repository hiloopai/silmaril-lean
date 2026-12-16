# Does regaining a whole atomic token imply prior visibility?

**Yes, along initialized runs of Neel Krishnaswami’s atomic RA pool.**
For every message `(value, U)` at time `t` in the location’s live history,
the owner’s view `V` already satisfies `t ≤ V.ts l` and `U ≤ V`.
The second inequality holds at **every** location. This says what the
owner sees before the next operation, without requiring it to have read
each message personally.

Krishnaswami poses the atomic version of (RA-V) in *ssa-v2*,
`notes/concurrent/ra/cas.md` §6, lines 823–829, referring to the lock
argument (R2) in `notes/concurrent/hiding.md` §3, lines 597–601. The text
at `9daa368d952fdf2143a269b7e345d5d424755cbb` is unchanged at
`160b170496130716d9d78849209f18feb0a1a2ce`. See the [notice][credit] and
[protocol port][protocols]. The invariant, run proofs and example below
are new. The step proofs adapt Krishnaswami’s `lean/SSA/RA/Atomic/WorldAt.lean`
and `WorldStep.lean` to retain choices hidden by the existential conclusions
of (RA-K). The machine, safety clauses and scheduler are unchanged.

## What is proved

Names below belong to [`SSA.AtomicVisibility`][api].
See the [definitions][defs] for the precise ownership and freshness conditions.

| Question | Result |
| --- | --- |
| What initializes the invariant? | `init` takes local `Protocols.ASafe`, a part joined with a fixed frame, known support of the whole, and no atomic cells, handles or locks. `empty` requires only a fitting world without atomic cells. Ordinary memory may already be present. |
| Can the real pool step with these choices? | `step` constructs a successor for **every** `RPoolStep` fresh for the world’s known names. The two postconditions must grow with those names. Neither visibility nor race freedom is an input to the construction. |
| What about arbitrary reachable states? | `reaches_visible` lifts each finite `RPoolReaches` from an initially cell-free fitting world. The endpoint agrees up to one finite permutation of the pool, views and memory. All whole-token threads in the constructed world have prior visibility. |
| What about a particular owner? | `reachable_visible` applies to **every** chain of compatible choices from the cell-free start. `full_of_token` extracts the required cell from a framed `atTok` at fraction one. For pre-existing atoms, `chain` and `full_visible` take initial `Covered` instead. |
| What does the caller observe? | `exits` preserves the outcome under the fresh-name binder. If the postcondition gives the whole token of the returned location, `exits_visible` gives visibility at the **original** result, view and memory. `mismatch_iff` characterizes the failed CAS branch at a reached whole token exactly. |

## Why the run matters

[`WholeToken.stale`][snapshot] exhibits a whole token, currency and
a compatible `AtInv` reserve with a stale CAS outcome. A physical pool
state has no field recording token ownership. An independent split of that
state need not describe how any thread acquired its token.

`Covered` keeps a witness for each message. Some positive share has a
view dominating the publication, which itself covers the timestamp.
[Allocation and updates][change] create witnesses. A writer can place
even its entire share in a deposit. A share of location *l* stored at
*k* carries the view of the last message at *k*. Unshare acquires that
deposit and retires only the unshared history. The [atomic clauses][extension],
[thread steps][threads] and [lock steps][locks] preserve these witnesses.
At a full owner, [`WholeToken.visible_iff`][snapshot] excludes every
other slot, including the reserve.

`Edge` records a physical step, a new fitting world and sufficient
conditions on share transport. It does not assume `Covered` at the
destination. `step` derives the conditions from the source world.
The result leaves the acquire in `unshare` intact. It makes no claim
about unrelated reassignments of ownership, arbitrary initial histories,
or eventual termination.

## Run the client

The [closed program][program] allocates zero and forks with half the token.
The child publishes one by CAS. The parent joins and returns the location.
[`Example.schedule`][example] gives an execution where the parent advances
from time 1 to 2 at join while memory stays fixed. `Example.regained`
recovers the full cell. `Example.completes` exhibits a raw exit with
the same two-message history as the stale snapshot.

Save this as `Client.lean` to use the universal result.

```lean
import Silmaril.SSA.AtomicVisibility.Thms

open SSA SSA.RAV SSA.AtomicVisibility

example {A : Type} [DecidableEq A] [Infinite A]
    {B : Finset A} {l : A} {V : RA.View A} {m : Mem A}
    (run : RPoolExitsV (Atomic.mach A) (Example.start A).cfg (Example.start A).mem B l V m) :
    ∃ h, m.val l = some ⟨h⟩ ∧ h.lastTs ≤ V.ts l ∧ h.lastVw ≤ V := by
  obtain ⟨h, mem, vis⟩ := Example.all_exits run
  exact ⟨h, mem, vis.last⟩

#check Example.completes
#check reaches_visible
#print axioms reachable_visible
```

```sh
m=Silmaril.SSA.AtomicVisibility.Thms
make check CHECK_TARGETS="+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
lake env leanchecker --fresh "$m"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 AtomicVisibility
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[protocols]: ../krishnaswami-protocols.md
[api]: ../../../../Silmaril/SSA/AtomicVisibility/Runs/Thms.lean
[defs]: ../../../../Silmaril/SSA/AtomicVisibility/Defs.lean
[program]: ../../../../Silmaril/SSA/AtomicVisibility/Example/Defs.lean
[example]: ../../../../Silmaril/SSA/AtomicVisibility/Example/Thms.lean
[snapshot]: ../../../../Silmaril/SSA/WholeToken/Thms.lean
[change]: ../../../../Silmaril/Proofs/SSA/AtomicVisibility/Change.lean
[extension]: ../../../../Silmaril/Proofs/SSA/AtomicVisibility/Extension.lean
[threads]: ../../../../Silmaril/Proofs/SSA/AtomicVisibility/Threads.lean
[locks]: ../../../../Silmaril/Proofs/SSA/AtomicVisibility/Locks.lean
