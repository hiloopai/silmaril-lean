# Comparing open pools before erasure

Neel Krishnaswami posed RA-O in *ssa-v2*, `notes/concurrent/ra/proofs.md`,
`logic.md` and `sc.md` at `b38772309c535fd1b8fd0c80639f50b3617641aa`.
See the [notice and original pin](../../../NOTICES/KrishnaswamiSSA/README.md)
and [source version](../../../docs/ssa/guides/ssa-krishnaswami-b387.md).
The environment design and comparison proofs here are new. They reuse
Krishnaswami's `lean/SSA/RA/{Over,Cons}.lean` and
`lean/SSA/Thread/{PoolParts,PoolEnv,PoolLawRelease}.lean`.

**Result.** For the open environments below, two trees at a current
part and view are RA-related exactly when they are SC-equivalent at
the erased part. Import [`Silmaril.SSA.RAVPool.Thms`](Thms.lean).
Names below belong to `SSA.RAV.OpenPool`.

| Claim | API and hypotheses |
| --- | --- |
| Comparability of arbitrary pools | `Calibrated.shows_iff`, `Calibrated.same_reports`. The pool fits, each thread is safe on its own part, the environment and public names satisfy `Pool.Known`, and each history is current at its associated view with support in the known names. |
| Lifting the entire table | `extend_history` preserves any one prescribed current history and view. `Valid.erase_part` and `Valid.parts` recover the public parts and lift every finite product using the actual histories. |
| Transitions in both directions | `step_erase`, `move_erase`, `Calibrated.lift_step`, `Calibrated.lift_move`. Matching preserves concrete names and the environment mark. `erase_sim` and `lift_sim` supply lockstep simulations. |
| Safety along open runs | `Calibrated.reach`, `Calibrated.not_fault`, `Calibrated.base_safe`. The last checks actions on the *unerased* product. |
| RA-O at a given view and part | `refines_iff` and `related_iff` identify the orders with `Pool.LeSRev` and `Pool.EquivSRev`. Require currency, known history/view support and monotone stop posts. `related_ret_iff` specializes to `Pool.EquivRev`. Safety of both trees is part of each order. |
| Which acquire–release law? | `Refines.acquire_release` for any share, `Related.acquire_release` for a whole cell and equivariant formula interpretation. Both require safety of both trees. The [whole-lock view conjecture](../RAVLock/README.md) concerns a different, raw observation. |

## Why erase the final lock view?

`acquire_release_return` constructs a run of three thread steps for an
unheld share of a free lock. There are no environment moves. If the
initial views are `V` (thread) and `L` (lock), the final lock and outbox
both carry `V ⊔ L`. The lock's original history returns to the invariant
and the thread's original history goes to the outbox.
`return_preserves_lock` proves that immediate return by a lone thread
with a still environment leaves the lock slot unchanged in **every** run.

`raw_publication_distinguishes` supplies a standard-machine example
with a whole lock and an empty invariant. Both starts are calibrated,
with identical stores. At a chosen name the lock starts at 0 and its
owner at 1, so the owner already dominates the publication. Both trees
reach the same public end and are `Related`. The three-step run
publishes 1, whereas every immediate-return run still has 0. Thus
RA-V would not justify comparing final tables by literal view equality.

## Environment and observations

[Definitions](Defs.lean) keep the public configuration plus a store
indexed by ownership slots. `partAt` combines a history with the
unchanged tokens. Base actions run on the full RA product, preserving
the actual frame. Fork and publication split histories and copy the
sender's view. Join, acquire, destroy and receipt from the outbox
combine histories and views. Detached stops contribute to the rest.
A held lock has no stored invariant to read.

Each `Pool.Env` controls the public moves. Its **single aggregate
slot** participates in the table operations. A quiet move may replace
its memory by any history over the requested memory, with a current
view at least as large as before. The other slots are untouched.
The policy cannot filter realizations of a public move by hidden
history, view or timestamp. For example, it cannot demand a stale
part at acquire. Every such policy lifts, including moving frames,
nonempty lock and child tables, and marked moves.

`shows` observes the **full public end** (including table, outbox,
tokens and rest), finite environment coverage, reaching an environment
state with internal divergence or a bottom thread, and runs with
infinitely many marked moves. Only the observation forgets history
data. Neither simulation assumes that transitions lift. The proof
uses the action, split, join, support and currency laws of `RAV.Over`,
instantiated by `RAV.over` on the standard history machine.
The tree comparison uses lifted formulas and posts as in RA-C.

The result is for this choice of open RA environments. It does not
assert agreement for arbitrary policies testing raw histories, nor
literal equality of final timestamps or lock views. The source's
`RAV.step_read_race` and `RAV.write_write_strict` illustrate why
currency and the choice of observation matter.

[Standard-machine client](../../../tests/ssa/RAVPool.lean)

```sh
lake build --wfail +Silmaril.SSA.RAVPool.Thms +Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnbridgeNode.Thms
lake env leanchecker --fresh Silmaril.SSA.RAVPool.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RAVPool.lean
```
