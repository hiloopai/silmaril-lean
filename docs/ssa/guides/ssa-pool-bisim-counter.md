# First-segment bisimulation and pool divergence

[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md) defined the
machines, bisimulation, resumptions and pools used here in *ssa-v2*,
revision `80df7eaef18731316a51ccf036a32b6eb662b033`. The witness and the
proofs in `Silmaril.SSA.PoolBisimCounter` are new.

**Raw pool divergence is not determined by first-segment bisimulation on
all finitely supported trees.** Two trees in the same resumption class
disagree on `Pool.DivAt` from the empty part beside a stationary environment.
Both trees are unsafe. Krishnaswami states (P7) for safe trees and identifies
the extension to all trees as a separate question in (G4). The example
rules out extending the existing observations unchanged to that domain.

## What the pool can see

The resource is a natural number. Join is addition, every frame fits and
no number contains a name. Thread identifiers are integer atoms with the
usual action of finite permutations. Both fork annotations denote the
singleton empty part, so the split is precise. The parent's handle and the
child's run token are managed by the ordinary pool rules.

| After the same fresh fork | Left | Right |
| --- | --- | --- |
| Parent | Increment, then halt | Halt |
| Child | Check, then `⊥` | Check, then `⊥` |

The check preserves a positive **whole** resource and faults at zero.
In `Halt.block`, halting returns `some ∅`. This violates the no-blocking
condition (I0) for model actions. In `Halt.fault`, halting returns `none`,
and every action satisfies (I0). Neither halt can take a step.

* **First segments.** Neither parent has an exit or divergence. Deleting
  its machine steps preserves the frame moves and their names, since
  resources have empty support and every frame fits. This preserves finite
  coverage and infinitely many marked moves. The fork matches at every
  result, including every child identifier returned to the parent.
* **Pool divergence.** Start with thread 0, an empty table and no run token
  beside `Pool.Env.still` with empty part. On the left, fork, increment in
  the parent, then check in the child. The whole is now 1, the child's part
  stays empty and the child reaches `⊥`. On the right every possible fork
  leaves the whole at zero. Neither thread is at `⊥` or can take a step.
* **Faults and safety.** Scheduling the check first can fault on either
  side. The scheduler's `Machine.out` therefore returns `none` for both.
  The `divAt` field of `Pool.ShowsLeS` has no fault guard. `Pool.LeS`
  separately requires safety of both trees. `LocalAct` guarantees frame
  independence only if the action is safe on the acting thread's own part.
  The check fails precisely this premise on the child's empty part.

## Lean API and source correspondence

Import [Thms](../../../Silmaril/SSA/PoolBisimCounter/Thms.lean). Names below
are in `Silmaril.SSA.PoolBisimCounter`. The [definitions](../../../Silmaril/SSA/PoolBisimCounter/Defs.lean)
use the original `SSA` types. Source paths in the table are relative to
`lean/SSA/` in the cited revision.

| New declarations | Source concepts |
| --- | --- |
| `w1`, `w2`, `equivariant`, `noInvent`, `localAct`, `noBlock` | `Run/Defs`, `Run/Equivariant`, `Run/Support`, `Ghost/Total`, `Par/Acts` |
| `precise`, `sem_smul`, `not_safe` | `Thread/Parts` and the safety clauses for fork and base actions |
| `supported`, `parents_bisim`, `spawn_bisim` | `Par/Along`, `Par/RelNom`, `Thread/Bisim`, `Thread/BisimLaws` |
| `left_divAt`, `right_not_divAt`, `counterexample`, `not_equiv` | `Thread/PoolParts`, `Thread/PoolEnv`, `Thread/PoolClosed6` |
| `masked_out` | `Thread/Pool` and `Run/Defs`, after erasing fork annotations |
| `no_divAt_on_res` | `Seg/Res`, via `Machine.toRes_eq_iff` |

For either halt mode and **every** finite set of known names,
`counterexample` gives `Bisim` together with failure of `ShowsLe` from left
to right. `ShowsLe` specializes `ShowsLeS` to the empty stop postcondition.
Even with known names fixed to `{0}`, `no_divAt_on_res` excludes **any**
predicate on `R Unit` that recovers this observation on every representative.

## Scope

The source discussion is in *The concurrent calculus*, `notes/concurrent/model.md`
§§5.2 and 5.7–5.10, `theorems.md` (G4) and (P7), and `lean.md` §7 item 9.
For the background to resumptions, §5.9 cites Sergey Goncharov, Lutz Schröder,
Christoph Rauch and Julian Jakob,
[*Unguarded Recursion on Coinductive Resumptions*](https://arxiv.org/abs/1405.0854v4).
The quotient used here is Krishnaswami's `Machine.res`.

Krishnaswami proves `Machine.Bisim.tEq` with safety hypotheses in
`Thread/TEqRefl`. Here `not_safe` excludes every part and postcondition for
the fork with this child. The results leave typed (P7), the resumption monad
laws, and interpretations that change how faults are observed untouched.
The machines are instances of the abstract machine API. No claim is made
about the standard heap or satisfaction of all axioms of a calculus signature.

## Verification

From the repository root, with the pinned Lean toolchain and Lake dependencies, run

```sh
lake build --wfail +Silmaril.SSA.PoolBisimCounter.Thms
lake env leanchecker --fresh Silmaril.SSA.PoolBisimCounter.Thms
```

To inspect the transitive axioms of the main results, use

```lean
import Silmaril.SSA.PoolBisimCounter.Thms

#print axioms Silmaril.SSA.PoolBisimCounter.counterexample
#print axioms Silmaril.SSA.PoolBisimCounter.no_divAt_on_res
#print axioms Silmaril.SSA.PoolBisimCounter.masked_out
#print axioms Silmaril.SSA.PoolBisimCounter.not_safe
```
