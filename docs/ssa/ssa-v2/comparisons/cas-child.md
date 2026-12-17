# CAS choice in a child thread

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/ra/cas.md` §6 at
`e12336bd2bf1086fc0c25a4b0fdf748215ba19a5`, proposes implementing
primitive choice by racing two compare-and-swap operations. The
[original pin and third-party credits][notice], [run-order calculus][rules]
and [atomic erasure][erasure] are unchanged. The interleaving and exact
deadlock proofs here are new Silmaril results about his RA scheduler.

**In every resource-typed context at the common closed hole judgment,
the two programs have the same possible projected returns, divergence
and deadlock. Both are fault free.** This includes arbitrarily nested
child positions, arbitrary common input assertions and compatible
initial frames. The choice allocates a cell, forks twice, joins both
children, unshares and frees the cell before returning.

## Use the theorem

Import [`Silmaril.SSA.CASChild.Thms`][api]. The namespace is
`SSA.CASChild`. For the [hypotheses of the typed comparison][typing],
take `ctx : CASTypedContext.At P Ax F φ C Q ψ G` and
`init : CASTypedContext.Initial P G V m`.

| Declaration | Use |
| --- | --- |
| `number_context ctx init` | Compare `number` and `pick` in the frozen signature `standard A`. They return 1 or 2. |
| `flipCas_context ctx init` | Compare `flipCas` and `primitive` in `tested A`, which adds a pure equality-to-one test. |
| `number_safe`, `flipCas_safe` | Compare the ghost-free fillings at any outer label type given safety of both physical programs. |
| `choice` | Replace the bound choice in any live physical thread slot. The continuation may capture finitely many names. Supply safety of both pools. |
| `replay` | Choose either winner in a live slot. Obtain a chain of actual scheduler steps avoiding any specified finite set, with the very same history memory at cleanup. No pool safety premise. |
| `unframe`, `frame`, `fresh_step`, `Returns.support`, `garbage` | Transport a physical action or bound the names and timestamps a future run can observe. |
| `deadlocks_iff`, `erase_deadlocks`, `transport` | Reflect and preserve deadlock through ghost erasure and lift a comparison to typed fillings. |

The first two theorems derive [both endpoint typings][endpoints].
The context and hole have empty value environments and arrow exits.
`At` uses the partial run-order rules allowed by `NoRoInv`. It types
the hole with input `F` and postcondition `F.wk`. `Initial` asks for
a current owned part satisfying the outer input at the initial main
obligation, alongside a compatible frame. There is no required hole
obligation level or position. The [joined child client][contexts] works
at any view and memory, with the parent's owned heap empty.

## What is observable?

The typed result is [`CASContinuation.Same`][same]. Its `.returns z`
compares reaching `Res.mk B (x, RAV.erase n)` in the two **annotated**
pools. This retains the result and the last value at every allocated
address in the final history memory, modulo restriction of fresh
names. `.faults`, `.diverges` and `.deadlocks` compare the three
possibilities separately. `.observed` gives equality of ordinary
projected output, which masks the set on a possible fault and includes
a marker for possible divergence. It has no deadlock marker.

Erasing ghost instructions from the **whole program** preserves its
ordinary history outputs under the typing. Projecting **at return**
forgets histories, timestamps and publication views. These operations
are distinct. The [typed publication example][contexts] still gives
unequal full history outputs, [even after instruction erasure][typing].
A later publication can carry a positive timestamp at the freed address.

## How schedules compare

1. [Relate the pools][compare] while one choice waits at its first
   instruction. In the other pool, the isolated prefix's main thread
   occupies the chosen slot. Track its private thread IDs separately
   from all names it has bound. The memory is a separating join of
   its private history memory with the current sibling memory.
2. [Match sibling steps][siblings] including forks, joins and locks.
   A sibling may detach the focus, so its mode is public. It cannot
   join the busy focus or name a private child. Physical action
   locality applies because the waiting pool is safe without the
   private cell. This argument imposes no locality condition on
   ghost guards.
3. [Recover each private step][steps] on the isolated pool. Each such
   step moves to a smaller subproof of the well-founded
   [isolation property][isolated]. At least one private thread
   is enabled before cleanup. The [run argument][wait] inducts on
   finite schedules and uses the scheduler's greatest fixed point
   for divergence. Siblings may run forever, or a thread may be at
   bottom. There is no fairness premise or common clock.
4. [At cleanup][finish] the private memory is empty and its children
   are gone. The sibling memory includes any changes made during the
   race. Views agree outside the bound names. Transport the existing
   [stale-timestamp theorem][stale] to the physical pool. [Replay][replay]
   the chosen result on the waiting side. Freshen steps against finite
   supports as needed. A reused name in a later return is itself
   bound, so an extra private restriction cannot change that return.
5. [Move the slot to a new child][fork] at every enclosing fork.
   Stoup lets compose continuations. The empty environment and
   equivariance rule out a closed thread or lock name on any other
   path to the literal hole. Apply the argument in both directions.
6. [Reflect deadlock exactly][dead] on equivariant machines with
   stuttering ghost steps and no blocked base action. A globally
   stuck pool then has neither an enabled ghost head nor a bottom
   thread. In the reverse direction, safety lets the annotated pool
   finish its pending ghost steps. The atomic machine satisfies these
   conditions. Possible divergence elsewhere does not weaken the
   deadlock result.

This establishes an operational comparison in the specified models.
It gives no equation derivation in the source calculus, no result for
arbitrary open holes or unsafe ghost guards, and no comparison of
probabilities, step counts, fairness or complete traces. It makes no
claim about a Sail implementation or a C library.

## Reproduce

The [context client][contexts] and [schedule client][schedule] import
only the public header.

```sh
set -e
api=Silmaril.SSA.CASChild.Thms
make check CHECK_TARGETS="+$api"
for f in tests/ssa/cas-child/*.lean
do
  lake env lean -DautoImplicit=false -DwarningAsError=true "$f"
done
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 CASChild
lake env leanchecker --fresh "$api"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[rules]: ../krishnaswami-run-order.md
[erasure]: ../krishnaswami-atomic-erasure.md
[typing]: cas-typed-context.md
[endpoints]: cas-choice-typing.md
[stale]: cas-continuation.md
[api]: ../../../../Silmaril/SSA/CASChild/Thms.lean
[same]: ../../../../Silmaril/SSA/CASContinuation/Defs.lean
[contexts]: ../../../../tests/ssa/cas-child/Contexts.lean
[schedule]: ../../../../tests/ssa/cas-child/Schedule.lean
[compare]: ../../../../Silmaril/Proofs/SSA/CASChild/Compare.lean
[siblings]: ../../../../Silmaril/Proofs/SSA/CASChild/Interference.lean
[steps]: ../../../../Silmaril/Proofs/SSA/CASChild/Steps.lean
[isolated]: ../../../../Silmaril/SSA/CASWinners/Flip/Thms.lean
[wait]: ../../../../Silmaril/Proofs/SSA/CASChild/Wait.lean
[finish]: ../../../../Silmaril/Proofs/SSA/CASChild/Finish.lean
[replay]: ../../../../Silmaril/Proofs/SSA/CASChild/Replay.lean
[fork]: ../../../../Silmaril/Proofs/SSA/CASChild/Fork.lean
[dead]: ../../../../Silmaril/Proofs/SSA/CASChild/Deadlock.lean
