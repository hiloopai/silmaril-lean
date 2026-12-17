# Can an owned store forget a pointer on feedback?

**Yes when the round equation is derivable in the revised standard
SC calculus.** The overwritten cell may hold the only copy of a
name. The two loops agree on all five observations of runs, even
when the conversion chooses among stores. The loop bodies and the
common exit can use threads.

[**Neel Krishnaswami**][notice] poses the part-changing simulation
problem in *ssa-v2*, `notes/concurrent/ghost.md`, lines 237–283 and
315–331 at `40205948d21147ae5b2b42aff969102051e0c930`.
These are independent proofs for his [SC order on runs][order].
The derivability result uses his [revised rules][rules] at
`aec6fb553e800aebde68380dab7b86ef6da49fba` and Silmaril's
[interpretation of derivations by ordinal tests][derived].

## Which direction follows?

Let `t` and `u` be the original and converted bodies, `e` the
exit and `h` the conversion. Write `;` for stoup substitution.
The two rounds are `P = t ; edge h` and `Q = h ; u`. The loops
are `X = fix e t` and `Y = h ; fix e u`.

| [API in `SSA.LoopConversion.Ranked`][api] | Check | Result |
| --- | --- | --- |
| `backward_tests` | `P ≤ Q` and `NoRankDrop J P Q` | Every well-founded mark test passed by `X` is passed by `Y`. |
| `backward` | Same, silence, finite internal branching up to renaming | `X ≤ Y` for all five observations. |
| `silent` | A forward backup for `h` | `h ; ⊥ ≤ ⊥` at the final label type. |
| `simulation` | `P ≃ Q`, `NoRankDrop J P Q`, a forward backup, finite internal branching up to renaming | `X ≃ Y`. |
| `standard_backward` | A derived outer square and silence | `X ≤ Y` on the standard SC heap. |
| `standard` | A derived outer square and a forward backup | `X ≃ Y` on that heap. |

Supply partial validity of both bodies and the common exit. The
backward rules also take partial validity of `h`. A forward backup
already implies it. General model assumptions are equivariance, no
invention, W1 and locality of the base actions. Finite branching
is needed only on the converted side for [divergence][div]. No
rule above assumes termination, a bound on live backedges or
finiteness of observer branching.

A [forward backup][backups] saves the original state while converting
it. Restoring the saved state undoes the change, and a pure projection
of the saved state implements `h`. Restoring and converting again
must be able to reproduce the projection. It may also have other
outcomes. The forward comparison with both bodies jumping straight
back gives `h ; ⊥ ≤ ⊥`. Thus it suffices to check the backup once.
[An owned store][store] and a finite choice of such stores have
backups, even if they lose names.

## Why compare ordinal ranks?

All finite mark counts and the existence of an infinite marked
run already transfer from `P` to `Q` by the round order. A
well-founded [test of marks][tests] can demand more. For instance,
one mark must lead to **one state** from which every finite number
of further marks is possible. The paths for different numbers may
differ. Passing every such test yields one infinitely marked run.

For the same fitting named observer on each round, consider the
relation of reaching a later state by a finite path ending in a
marked move. When it is well-founded at both starts and the rank
of `Q` is at least ω, [`NoRankDrop`][rank] asks that the rank of
`P` be at most that of `Q`. It mentions neither loop. This is the
only extra comparison needed to transfer all the tests. On the
standard heap, `RunOrder.SC.Std.noRankDrop_of_derivation` supplies
it for `RunOrder.Ref.CDerOn` with the fixed specifications, effects
and axioms, any rule selector and the **true** equation flag.

1. [Unroll the original rounds][rounds] with the entire converted
   loop as fallback. The test comparison on one round bounds each
   finite unrolling by that fallback, using sequencing on both sides.
2. [Follow the original finite path][path] to the next required mark.
   Each time the active thread would cross a pending backedge, unfold
   enough rounds to expose its step. To compare the unfolding with
   the fallback, place all other threads in the observer.
3. [Induct on the test][walk]. Both pools can take the same marked
   move. Propagate the smaller test from that point. For a family,
   keep the same synchronized pair for every member. The proof keeps
   lost names available at the backedge, before replacing the thread.
4. [Combine the observations][equation]. The [finite tests][finite]
   and endpoint divergence give the other four backward inclusions.
   The forward backup and opposite round order supply `Y ≤ X`.

**Open boundary.** The semantic round equation alone has not been
shown to rule out an ordinal drop on the standard heap. The
[private-name test for pointer overwrites][pointer] still applies
when no derivation or rank comparison is available. The general
forward conjecture for a silent, total conversion without thread
formers is open here if it has no known backup. No new rule has
been added to the calculus. The derivation theorem concerns the
specified revision, including its effects and law table.

## A parameter-dependent store

Both address and contents can depend on the environment and current
parameter. The update must establish the new invariant. The old
contents can be arbitrary.

```lean
module

import Silmaril.SSA.LoopConversion.Ranked.Thms
import Silmaril.SSA.LoopConversion.Flush.Thms

namespace SSA.Designated.SC.Std.Flush
open SSA.Std Designated.Ref LoopConversion
open scoped ProdAlg

example {A : Type} [DecidableEq A] [Infinite A] {Γ : Ctx sigD16} {ξ : Comp Γ} {U : sigD16.Ty}
    (l : Tm sigD16 .pure (U :: ξ.ctx) (.base .loc)) (v : Tm sigD16 .pure (U :: ξ.ctx) (.base .val))
    {M N : LTyR (thr A).parts Γ (.arr U)} (upd : Updates (ξ := ξ) l v M N)
    {k : sigD16.LTy} {K : LTyR (thr A).parts Γ k}
    {t u : CTm (thr A) Γ ξ (.prod k (.arr U)) (.lab (.arr U))}
    (a : CValidLab (.prod K M) t M) (b : CValidLab (.prod K N) u N)
    (sq : RunOrder.Ref.CDer (specs A).lift (eff A) (ax A)
      (.eqLab true (.prod K N) (t.ssubst (Labels.edge (flush l v))) ((flush l v).ssubst u) M)) :
    CEqLab (PoolOrders.SC.Std.poolEq A) K (.fix .stoup t) ((flush l v).ssubst (.fix .stoup u)) M :=
  Ranked.standard (SafeRel.ValidLab.stoup (R := scPart (thr A)) scPart_ret K)
    a b sq.toOn (forwardBackup l v upd)

end SSA.Designated.SC.Std.Flush
```

The [client][client] uses a choice of writes. It also constructs a
semantic square by moving a store from the start of each round to
the initial entry and each backedge. The body can exit or repeat.
The test uses cell 0 containing pointer 1 to refute name retention
and proves that a positive choice bound violates the single-outcome
condition.

```sh
m=Silmaril.SSA.LoopConversion.Ranked.Thms
lake build --wfail "+$m" +Silmaril.SSA.LoopConversion.Range.Thms +Silmaril.SSA.LoopConversion.Flush.Choice.Thms
for c in Ranked Divergence; do
  lake env lean -DautoImplicit=false -DwarningAsError=true "tests/ssa/loop-conversion/$c.lean"
done
lake env leanchecker --fresh "$m"
make check CHECK_TARGETS="+$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[order]: ../krishnaswami-pool-orders.md
[rules]: ../krishnaswami-run-order.md
[derived]: ranked-derivations.md
[api]: ../../../../Silmaril/SSA/LoopConversion/Ranked/Thms.lean
[div]: loop-divergence.md
[backups]: loop-alternatives.md
[store]: loop-flush.md
[tests]: rank-uniformity.md
[rank]: ../../../../Silmaril/SSA/Refinement/UniformSwap/RankBound/Defs.lean
[rounds]: ../../../../Silmaril/Proofs/SSA/LoopConversion/Ranked/Rounds.lean
[path]: ../../../../Silmaril/Proofs/SSA/LoopConversion/Divergence/Interaction.lean
[walk]: ../../../../Silmaril/Proofs/SSA/LoopConversion/Ranked/Walk.lean
[equation]: ../../../../Silmaril/Proofs/SSA/LoopConversion/Ranked/Equation.lean
[finite]: loop-cuts.md
[pointer]: loop-pointer.md
[client]: ../../../../tests/ssa/loop-conversion/Ranked.lean
