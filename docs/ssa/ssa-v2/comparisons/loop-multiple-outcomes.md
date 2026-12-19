# Moving a choice of heap updates across a threaded loop

**The conversion can return different values and leave different heaps.**
On the designated standard SC heap, the [two-way round square][square]
implies the full loop equation if each original round joins its children.
It even suffices for the original pool to drain at feedback in arbitrarily
long batches. The converted round and the common exit may leave children
running. The conversion may erase names, including newly joined thread IDs.

[**Neel Krishnaswami**][notice], *ssa-v2*,
`notes/concurrent/ghost.md` lines 237–283 and 315–331 at
`40205948d21147ae5b2b42aff969102051e0c930`, proposes directional
loop simulations in case (c). We use his label judgments, standard
machine, order on runs and gated observers. The batch argument and
the resulting rules below are independent Silmaril proofs. His later
[pure-map question][unif] and [token separation results][sides] at
`efc4d371f26243b144b542219110dfae3b6fc4c4`, refinement §4.15, concern
different hypotheses. See the [third-party references][papers].

## Apply the rule

Import [`Silmaril.SSA.LoopConversion.SilentTransfer.Multiple.Thms`][api].
The namespace is `SSA.LoopConversion.SilentTransfer`. Write `;` for
stoup substitution. The original round is `t`, the converted round is
`u`, the conversion is `h` and the common exit is `e`. The backedge
`edge h` runs `h` on right returns and passes left exits through.

Supply four partial `CValidLab` judgments and the two tests
`Labels.Private h` and `Terminates J h`. The first requires local code
using stable model actions on every branch. The second excludes
autonomous divergence on admitted input heaps. Total validity supplies
convergence by `terminates_of_total`. There is no empty-token premise.

| Theorem | Additional premises | Result |
| --- | --- | --- |
| `backward_of_drained` | `t ; edge h ≤ h ; u` and drained original batches | `fix e t ≤ h ; fix e u` |
| `simulation_of_drained` | Two-way square and drained original batches | Loop equality |
| `simulation_of_joinedBatches` | Two-way square and arbitrarily long structurally joined batches | Loop equality |
| `simulation_of_joined` | Two-way square and each original round structurally joined | Loop equality |

All comparisons use the five observations of the [order on runs][order].
The square is tested on every admitted original input. It need not
compare the branches of a conversion separately.

[**DrainedBatches**][defs] fixes an environment and an obligation.
For each admitted parameter and part and each named fitting start
with a single root, choose arbitrarily large lengths. For every
reachable state of a batch of the chosen length, if the root has
posted a right return, the live pool is empty. The lengths may
depend on the start. There is no condition on left returns, on the
table or residual ownership, or on threads in the observer.
`DrainedBatches.of_joinedBatches` obtains this test from the existing
[structural criterion][joined].

## Why one execution has infinitely many marks

[The earlier comparison][square] gives the converted-to-original order and settles
autonomous divergence. Its single-outcome proof could undo the
conversion and recover the same result on every reexecution. Here
we select an outcome **after** determining which test the suffix must pass.

1. [Well-founded tests][tests] ask for another marked move or for an
   arbitrary family of tests at the same state. `Sys.MarkRank.inf_iff`
   identifies passing every test with having one infinitely marked run.
   Passing every finite count alone would leave a gap.
2. A long enough [batch][gate] contains a real mark before a feedback
   result can be consumed. If changing the continuation preserves the
   infinite execution, the iterated square already suffices. Otherwise
   there is a marked original feedback with an infinitely marked suffix.
3. By [induction][lift] the new suffix passes the smaller test before
   conversion. [`Pool.UniformSwap.advance_test`][advance] schedules a local
   instruction first without losing that test. It uses finite branching
   of the machine modulo renaming, with arbitrary observer branching.
   [Iteration to return][choose] gives a concrete result and heap.
   The public `private_test_iff_exit` and `replay_private` apply even
   beside live siblings and require no square.
4. [Hold the original return][hold] and replay that choice before
   posting the converted result. Because the original batch is drained,
   [the ends test][match] matches the full endpoint and observer flag.
   The table, tokens, residual part and peer determine the same merged
   pool with the converted continuation. A change of reservation
   preserves the test by fresh renaming. Reading the flag back gives
   the required real mark before this suffix.

## Limits

For live workers with only base actions to stop, see [the detached-worker rule](loop-detached.md).

If children remain live at feedback, the constructed endpoint may
fail the empty-pool premise of `Ends`. Finite coverage alone does
not identify the surviving threads. General transfer of marks in
this situation remains open here, including the extension of the
[single-outcome loss rank][loss] to arbitrary choices. No necessity
of drain or uniqueness is asserted. Semantic silence alone does
not supply the private-step replay used here. These theorems prove
semantic comparisons and make no claim of syntactic derivability.

## Run the client

The [named client][client] starts root 3 with cell 0 pointing to 1
and ID 2 as part of the parameter. `initialized` and `poolPaths`
give internal SC paths to both return tags with the respective
stored numbers 0 and 1. `different`, `notSingle`, `notPure`,
`erasesPointer` and `threaded` check the distinctions. Both
rounds fork and join. The first also writes 2 and restores the
chosen number before the fork. `roundSquare` uses the store law
to remove those writes. `equation` applies the new rule. The
choice repeats on feedback with a fresh joined ID.

For a binary choice between arbitrary private labels, save this as
`Example.lean`.

```lean
module
import Silmaril.SSA.LoopConversion.SilentTransfer.Multiple.Thms
import Silmaril.SSA.LoopConversion.Alternatives.Thms

namespace SSA.LoopConversion
open Designated.Ref Designated.SC Designated.SC.Std
open scoped ProdAlg

theorem simulate_choice {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {B : SSA.Std.sigD16.Ty}
    {l k n : SSA.Std.sigD16.LTy} {J : LTyR (thr ℕ).parts Γ (.arr B)}
    {L : LTyR (thr ℕ).parts Γ l} {K : LTyR (thr ℕ).parts Γ k} {M : LTyR (thr ℕ).parts Γ n}
    {e : CTm (thr ℕ) Γ ξ l (.lab k)} {b c : CTm (thr ℕ) Γ ξ n (.lab (.arr B))}
    {t : CTm (thr ℕ) Γ ξ (.prod k (.arr B)) (.lab (.arr B))} {u : CTm (thr ℕ) Γ ξ (.prod k n) (.lab n)}
    (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J) (vu : CValidLab (.prod K M) u M)
    (vb : CValidLabT M b J) (vc : CValidLabT M c J) (pb : Labels.Private b) (pc : Labels.Private c)
    (sq : UniformDer.Square (PoolOrders.SC.Std.poolEq ℕ) K J M t u (Labels.choose b c))
    (ok : ∀ γ x, Pool.UniformSwap.Joined ∅ (t.den γ x)) :
    CEqLab (PoolOrders.SC.Std.poolEq ℕ) L (.fix e t) ((Labels.choose b c).ssubst (.fix e u)) J := by
  have v := Labels.choose_total vb vc
  have p := Labels.choose_private pb pc
  exact SilentTransfer.simulation_of_joined ve vt vu v.forget p (SilentTransfer.terminates_of_total p v) sq ok

end SSA.LoopConversion
```

Run from the repository root.

```sh
m=Silmaril.SSA.LoopConversion.SilentTransfer.Multiple.Thms
lake build --wfail "+$m" +Silmaril.SSA.LoopConversion.Alternatives.Thms \
  +Silmaril.SSA.LoopConversion.Reset.Thms +Silmaril.SSA.Refinement.UniformReserve.Fork.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/loop-conversion/MultipleOutcomes.lean
lake env lean -DautoImplicit=false -DwarningAsError=true Example.lean
make check CHECK_TARGETS="+$m"
lake env leanchecker --fresh "$m"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[order]: ../krishnaswami-pool-orders.md
[papers]: ../papers.md
[unif]: krishnaswami-fix-unif-runs.md
[sides]: ../krishnaswami-pool-sides.md
[square]: loop-silent-transfer.md
[loss]: loop-loss-descent.md
[api]: ../../../../Silmaril/SSA/LoopConversion/SilentTransfer/Multiple/Thms.lean
[defs]: ../../../../Silmaril/SSA/LoopConversion/SilentTransfer/Multiple/Defs.lean
[joined]: ../../../../Silmaril/SSA/LocalDivergence/Runs/Observer/Joined/Thms.lean
[tests]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Rank/Thms.lean
[advance]: ../../../../Silmaril/SSA/Refinement/UniformSwap/RankAdvance/Thms.lean
[gate]: ../../../../Silmaril/Proofs/SSA/LoopConversion/SilentTransfer/Multiple/Gate.lean
[choose]: ../../../../Silmaril/Proofs/SSA/LoopConversion/SilentTransfer/Multiple/Choose.lean
[hold]: ../../../../Silmaril/Proofs/SSA/LoopConversion/SilentTransfer/Multiple/Hold.lean
[match]: ../../../../Silmaril/Proofs/SSA/LoopConversion/SilentTransfer/Multiple/Match.lean
[lift]: ../../../../Silmaril/Proofs/SSA/LoopConversion/SilentTransfer/Multiple/Lift.lean
[client]: ../../../../tests/ssa/loop-conversion/MultipleOutcomes.lean
