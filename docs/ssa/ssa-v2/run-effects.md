# When does refinement preserve an SSA effect?

A region or label below a partially typed one inherits its type, including
all promised effects. The comparison must observe possible joint deadlock.
At a shared lock the older four observations can miss it.

**[Neel Krishnaswami][notice]** designed these effects in *ssa-v2*,
`notes/lab-assertions-fork.md`, decisions 54, 66, 67, 69 and 71.
The additive pin for decision 71 is
`82249052880d07eb4691bd2e97a2c4e9e61f5a89` (17 December 2026).
Only that note changed from [`4173ea21`](krishnaswami-pool-orders.md).
Both have Lean tree `429696a80fb8e02146af1ee6e3e17ceab7882055`.
The [original port][notice] at `80df7eaef18731316a51ccf036a32b6eb662b033`
and all subsequent author releases keep their definitions and proofs.

Silmaril supplies the new [semantic rules][api] in `SSA.RunEffects`.
They use Krishnaswami’s SC pools, observations, machine predicates and
typing syntax. His plan in `notes/concurrent/invariant-safety.md` §6
(M3, M5, M6) and `notes/concurrent/refinement.md` §§4.5(ii), 4.14
leaves the treatment of multiple exits open.
The later [§7 interpretation](reserved-effects.md) settles that choice,
separates destination tags and allows extra names for deterministic witnesses.

## Read the order at one entry

Fix the machine, formula interpretation, principal stop post, reservation
of known names and owned part. Write `c ≤ d` for `Pool.LeR`. Both trees
are valid on runs for unrestricted returns. At every named, fitting start
extending the reservation, every observation of `c` must be possible for
`d`. Region and label comparisons use `LeRet`, with empty stop post.

| [Predicate][bounds] | Required at that entry |
| --- | --- |
| `Ro` | One `x` with `c ≤ ret x`, or `c ≤ ⊥`. The chosen bound is common to all observers. |
| `Det` | One supported base machine tree `b` with `c ≤ b.thrF`. On **each** compatible extension of the owned machine state, `b` cannot fault and has one outcome modulo binding of fresh names. Divergence can be the sole outcome. |
| `Nb` | No reachable configuration with a live thread, none at bottom, in which neither the pool nor the observer can move. This alone promises neither fault freedom nor termination. |

[Lower closure][laws] follows by transitivity for `Ro` and `Det` and
by inclusion of the fifth observation for `Nb`. Mutual refinement
preserves each predicate. For instance, `Holds.congr` transports a
known predicate through [delaying private stores in a loop](comparisons/loop-conversion.md). `Ro` implies both others. `Det.nb` uses I0,
`∀ a w, M.step a w ≠ some ∅`. In particular, bottom satisfies all
three. A claim of termination needs its own proof.

## Typing and the choice about exits

[Reg and Lab][typing] require safety and check each promised predicate
at each admitted input and reservation. Partial safety is `scRuns`.
`At` checks the predicate and run validity for `Fx.restr (postD …) L.fx π`.
At an exit the returned part must satisfy the destination assertion at
some permitted lockset, and that destination must promise the predicate.
The predicate itself sees no obligation token.

**Local design choice.** For multiple exits the single `x` in `Ro`
includes the destination and its value. It may vary with the entry.
The destination-effect check is also a Silmaril choice. Decision 71
settles neither convention. The old segment post `postE` fixes the
entry lockset for `ro`. Here decision 69 supplies a lockset condition
on the invariant rule.

| Rule | What the proof needs |
| --- | --- |
| [`Reg.sub`, `Lab.sub`, `eqEffect`][sub] | W1 and pointwise run refinement. A semantic equation may have a different output stoup. No derivation flag or separate lower partial triple. Total subsumption keeps the lower `scTot` triple. |
| [`Reg.roInv`][inv] | W1, a read-only type and independence of the lockset for the invariant or for every exit assertion. Both safety and the effect survive a separating frame. |
| [`Holds.bind_ro`][seq], [`Reg.slet_ro`, `Lab.slet_ro`][stoup] | A read-only prefix, supported continuation and the machine laws below. `Ro.matchPost` gives an admitted return at the unchanged part or a bottom bound, even if there is no fitting start. |
| [`Det.rigid`, `eq_of_choice_det`][det] | The upper **program** is deterministic and total on open runs. W1, persistent actions, equivariance, no invention, equivariant formulas and I0 suffice. A [fitting start][exit] then gives an exit of the base bound. The choice equation supplies the endpoint triples. |
| [`Reg.acquireSeq`][acq] | A legal fraction, a typed continuation under the invariant and held share, and the machine laws below. The resulting tags are the intersection of `acquireFx x` and the continuation’s tags. |

The typed sequencing and lock rules use W1, equivariance, no invention
and locality of the underlying machine. Locality supplies persistence.
The thread model supplies equivariance of formulas. Open-run totality in
the determinacy rule excludes autonomous divergence and joint deadlock
beside every observer. It is a separate hypothesis from `scTot`.
The [client][client] applies the rule to fresh allocation and exhibits
a divergent deterministic upper term for which reversal fails.

## Whole and shared acquisition

[The heap example][heap] acquires a lock guarding a heap cell and exits
with its held share, the protected cell and the updated obligation.
`before_mem` supplies a precondition witness at every valuation.
[Whole acquisition][locks] can step even after intervening observer
moves. For every rational `0 < x < 1`, the idle observer can hold
`1 - x` of a lock with a precise invariant. At the bare cell of share
`x` this blocks **any** continuation, including an immediate release.
`Example.nb_iff` proves the heap program has the nonblocking type
exactly at `x = 1`. For every smaller legal fraction, `Example.share_iff`
proves that the program meets its partial triple but earns none of the
three tags.

```lean
module
import Silmaril.SSA.RunEffects.Thms

open SSA SSA.RunEffects SSA.RunEffects.Example
open SSA.Std (half_pos' half_le_one)

example : Reg .part (after (A := ℕ) 1 one_pos (le_refl 1)) takeLock
    (before 1 one_pos (le_refl 1)) Fx.nbOnly := whole

example : ¬ Reg .part (after (A := ℕ) (1/2) half_pos' half_le_one) takeLock
    (before (1/2) half_pos' half_le_one) Fx.nbOnly :=
  fun h => (half_iff _).mp h .nb trivial
```

## Migration and scope

Use `Reg` with direct `Fx` tags for the new acquisition rule.
`Typed` reads the typing forms of the historical `CJudg` through
`CEffAlg.fx`. The old algebra’s `not_acquire1` forbids even `nb`
on that generator. Neither the algebra nor its segment-based soundness
theorems change. See also the [earlier determinacy rule](comparisons/run-determinacy.md).

This extension proves the listed semantic rules. It does not interpret
every historical derivation or prove general effect composition for
arbitrary prefixes, loops or forks. It makes no RA transfer claim.
The stage-2 plan in `notes/concurrent/refinement.md` §4.15 at
`212a869c4e9041f8e76f2ae708ad5dfabe25f039` is separate from decision 71.

## Reproduce

```sh
lake build --wfail +Silmaril.SSA.RunEffects.Thms \
  +Silmaril.SSA.Refinement.DeterministicPools.Allocation.Thms \
  +Silmaril.SSA.Refinement.DeterministicPools.Sharpness.Thms
lake env lean -DwarningAsError=true tests/ssa/krishnaswami/RunEffects.lean
lake env leanchecker --fresh Silmaril.SSA.RunEffects.Thms
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 RunEffects
make check CHECK_TARGETS='+Silmaril.SSA.RunEffects.Thms'
node tests/ssa/krishnaswami/check_docs.cjs
```

The audit expects zero upstream topics in this independent extension. The audit starts
from every public and proof module under `RunEffects` and follows
dependencies through private proof bodies.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/RunEffects/Thms.lean
[bounds]: ../../../Silmaril/SSA/RunEffects/Bounds/Defs.lean
[laws]: ../../../Silmaril/SSA/RunEffects/Bounds/Thms.lean
[typing]: ../../../Silmaril/SSA/RunEffects/Typing/Defs.lean
[sub]: ../../../Silmaril/SSA/RunEffects/Typing/Thms.lean
[inv]: ../../../Silmaril/SSA/RunEffects/Invariant/Thms.lean
[seq]: ../../../Silmaril/SSA/RunEffects/Sequence/Thms.lean
[stoup]: ../../../Silmaril/SSA/RunEffects/Stoup/Thms.lean
[det]: ../../../Silmaril/SSA/RunEffects/Determinacy/Thms.lean
[exit]: ../../../Silmaril/SSA/Refinement/DeterministicPools/RunEffects/Thms.lean
[acq]: ../../../Silmaril/SSA/RunEffects/Acquire/Thms.lean
[locks]: ../../../Silmaril/SSA/RunEffects/Locks/Thms.lean
[heap]: ../../../Silmaril/SSA/RunEffects/Heap/Thms.lean
[client]: ../../../tests/ssa/krishnaswami/RunEffects.lean
