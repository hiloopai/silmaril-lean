# Action contracts and ghost observations on SC runs

A sequentially consistent (SC) action with a valid specification can
be followed by a continuation proved **valid on runs**. The continuation
may rely on the reply, its promised freshness and the returned part.
The same rule holds for a functional ghost observation. Neither proof
requires threadwise safety of the continuation.

These independent [Silmaril proofs][api] check the hand argument for
`(op)` and the unchecked `(observe)` row in [Neel Krishnaswami][credit]’s
*ssa-v2*, `notes/concurrent/invariant-safety.md` §1.5. The revision is
`2920f0f3eb2c1874a37c06ca02597b38f0f5f505`. The source of the exchange
rule and decision 68 is `signature-proposal.md` §1.7.

## What can cross the action?

Suppose a thread owns the precondition of a read and a separate frame
`F`. It can give the next program the postcondition of the read and
a frame assertion `F'(x)` depending on the reply. Each holding in
`F` must satisfy `F'(x)` for every `x`. The action keeps the actual
frame. No resource crosses between the thread and a shared cell.

| In `SSA.Refinement.RunAction` | Use |
| --- | --- |
| `opAt`, `op` | Check one specification with its freshness flag or each entry of a table. Feed `opAt` to `Ref.SafeRel.ValidReg.op` or `opFresh` for a region. |
| `exchange` | Apply the rule with a result-dependent frame. For a fresh contract the continuation is checked only for replies disjoint from the names of the environment. |
| `observe` | Check functionality where the framed precondition is inhabited. The continuation keeps the precondition and learns that the reply equals the specified witness. |
| `bind_at` | More generally, use a safe prefix with any intermediate post and a run-valid continuation. No support hypothesis on the intermediate post is needed. |

The hypotheses are those of `safety.md` §4.1. The machine is equivariant,
invents no names and has local actions. W1 says the names of a joined
resource are the union of the names of its parts. The thread model
provides equivariance of formula interpretation. The environment
supports the continuation. `Spec.Valid` includes nonempty outcomes
on the precondition in every compatible frame. No global progress
assumption, effect algebra or equation axioms enter these proofs.

**Why this works.** Apply Krishnaswami’s SC safety clause with an
immediate return. Record the framed post and freshness in the
intermediate assertion. [H2](../krishnaswami-validity.md) gives run
validity of this prefix. [Sequencing](run-bind.md) resumes with the
actual part, knowing its names and the reply’s names. The intermediate
lockset witnesses the next precondition. Updating it does not change
the final existential lockset test. The principal may return but has
an empty stop post. Blocking and divergence remain possible.

## Try the standard heap model

The public proof uses the indexed API and Krishnaswami’s live-stop
predicate `Pool.ValidRuns` via [`livePart`](run-validity-bridge.md).
Allocation is the fresh operation among read, write, allocate, free
and flip. Save the following as `Client.lean`.

```lean
module

import Silmaril.SSA.Refinement.RunAction.Thms
import Silmaril.SSA.KrishnaswamiDec16.Std.Specs.Thms
import Silmaril.SSA.KrishnaswamiDec16.Std.Thr.Thms

namespace SSA.Std

open Refinement RunValidity.Bridge

example : (livePart (thrD16 ℕ)).Op (specsD16 ℕ) :=
  RunAction.op equivariantD16 Heap.w1 noInventD16 localActD16 specs_validD16

example : (livePart (thrD16 ℕ)).OpAt allocSpecD16 True :=
  RunAction.opAt equivariantD16 Heap.w1 noInventD16 localActD16
    allocSpecD16 allocSpec_validD16

example : (livePart (thrD16 ℕ)).Observe :=
  RunAction.observe equivariantD16 Heap.w1 noInventD16 localActD16

#print axioms RunAction.exchange

end SSA.Std
```

```sh
m=Silmaril.SSA.Refinement.RunAction.Thms
lake build --wfail +$m +Silmaril.SSA.KrishnaswamiDec16.Std.Specs.Thms +Silmaril.SSA.KrishnaswamiDec16.Std.Thr.Thms
lake env lean -DwarningAsError=true Client.lean
lake env leanchecker --fresh "$m"
```

## What changed in the source?

The six commits since [`00732838`](../krishnaswami-pool-laws.md) change
nine of the 45 notes and 173 Lean files. The Git trees are
`4713d4bd820b50705183bd59b56170b9ae12e230` for `lean/` and
`e7f4a8d2a0ed086ed9c50596ff34f0cfe1f6b187` for `notes/`.
All note names below are relative to `notes/concurrent/`.

- **B3** in `signature-proposal.md`, `bridge.md`, `ghost.md`,
  `model.md` and `signature.md`. The [interpretation](../krishnaswami-syntax.md)
  supplies values, pure operations and the choice of `flip`.
  A model supplies the machine and its `flip_step` law. Concurrent
  terms and judgments can be formed before choosing a machine.
  The [effect guarantees](../krishnaswami-validity.md) still require
  `CEffAlg.ActValid` for the chosen machine.
- **B4a** in `signature-proposal.md` and `lean.md`. Krishnaswami’s
  `OpSpec` adds a specification annotation, a side condition and
  resources to take and put. `SafeRel.opXAt_lift_iff` proves
  `OpXAt (sp.lift T) fr ↔ OpAt sp fr` for any relation.
  Both resources are empty at the lift. The unit laws reduce the
  exchange to the frame inclusion in `exchange` above. The overview
  calling all of B4 unstarted is out of date. B3′, B4b (typing with
  genuine exchange) and B5–B7 are plans at this cut.
- **Decision 68** in `syntax.md` §3.8, `safety.md` and `lean.md`.
  `Interpretation.Observable` defaults to true. Concurrent typing,
  congruence, typed contexts and the safety clause ask it of the
  family wherever the precondition is inhabited. SC and non-atomic
  release–acquire (RA) use the default. The equation schema
  `CLaw.observe` and the sequential `Der.observe` still lack this
  premise. Removing the operation from the interface is a proposal.

**Atomic RA needs an instance.** The physical observation cannot
read logical protocol shares. In the [independent mixed-machine
proof](mixed-safety.md), `NoCell` means that deleting cells preserves
membership at the **same reply**. This suffices and allows more families
than requiring empty cells at entry. Functionality alone fails
(`aPart_not_observe`). That example concerns a clause quantified over
holdings. It establishes neither a reachable failing program nor
failure of the separate equation schema.

## Pool refinement and adequacy

In `refinement.md` §§4.11–4.12, Krishnaswami’s O1 proof
`sound_of_covers` pulls the invariant **backwards**. The lower thread
and its descendants must be fault-free beside the remaining pool.
Every finite observer state they reach must be reachable on the upper
side. If the upper pool is sound, a first fault of a sibling below
would also occur above. `ShowsFinS.sound_back` obtains these premises
from finite comparison and lower run validity. The independent
[`Free.of_covers`][pull] works directly on two splits with the same
sibling, using W1 and persistent actions.

Krishnaswami uses this direction at loop boundaries even for a mixed
pool no run visits. The infinite comparison uses the finite comparison
and still uses safe rounds. It concerns four observations. The
[finite cut theorem](context-order.md#loop-cuts) separately preserves
the fifth, joint deadlock, with the same observer endpoint on all
sufficiently long cuts. Silmaril’s [synchronization and loop congruence](context-order.md#replacing-a-continuation-and-iterating-a-comparison)
compare all five. The loop theorem requires threadwise safety of both
bodies in partial mode on a common monotone restart invariant. A triple for a
loop with only run-valid body premises (J6) and the full revised
interface (O4) are separate goals.

| To compare | Public result |
| --- | --- |
| Two programs in sequence | [Prefix replacement](context-order.md#replacing-the-prefix-of-a-sequence) in the five-observation order requires both composites in the no-fault domain. [Fork reordering](reorder.md) also checks local totality. |
| Typed trees or two base computations | [P7 and P9(a)](typed-endpoints.md) keep the same dead observer endpoint under I0, which excludes a defined action with no outcomes. |
| Closed SC outcomes | [P5–P6](scheduler-adequacy.md) can use principal-only returns without W1. [Blocked choice](closed-outcomes.md#why-i0-matters) explains the need to account for empty actions when I0 is absent. |
| Closed, non-atomic SC and RA runs | [Safety and framed exits](closed-over.md) follow from SC run validity with empty stop post and a current owned view. Two-program comparison also uses I0. Open RA observers and atomic protocols require separate arguments. |

[api]: ../../../../Silmaril/SSA/Refinement/RunAction/Thms.lean
[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[pull]: ../../../../Silmaril/SSA/Refinement/NoFault/Bridge/Pullback/Thms.lean
