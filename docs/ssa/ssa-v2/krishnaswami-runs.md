# Neel Krishnaswami’s SSA proofs about pool runs

**Neel Krishnaswami** wrote *ssa-v2* and the proofs at
`5f29657e4c03b9bd407e591ba9a912bad3c82c35` (16 December 2026).
Silmaril publishes them with his permission. The [notice](../../../NOTICES/KrishnaswamiSSA/README.md)
credits the original development at `80df7eaef18731316a51ccf036a32b6eb662b033`
and its third-party sources. This release extends the
[validity proofs](krishnaswami-validity.md) without changing earlier Lean imports.
Silmaril supplied the layout, name tables, two compatibility lemmas and clients.
The [next release](krishnaswami-pool-laws.md) proves the frame, fork and
forgetting rules for partial validity and combines sound pools.

Import [`Silmaril.SSA.KrishnaswamiRuns.Thms`](../../../Silmaril/SSA/KrishnaswamiRuns/Thms.lean)
or choose `Generic.Thms`, `Models.Thms`, `SC.Thms` or `RA.Thms` under the same prefix.

- [Which triples survive refinement?](#validity-and-the-pool-order)
- [When can a thread step or be replaced?](#local-faults-and-pool-simulations)
- [What carries over to the machine with CAS?](#transport-to-the-atomic-machine)
- [Source changes and name lookup](#the-six-commits)
- [Reproduce the checks](#recheck)

## Validity and the pool order

[H2](krishnaswami-validity.md#h2-gives-validity-on-pool-runs) derives partial
run validity from coinductive safety for monotone return and stop posts.
**The converse fails even with fixed posts.** This example uses an allocated
cell and the smallest initial name set containing its address.

```lean
module

import Silmaril.SSA.KrishnaswamiRuns.SC.Thms

open SSA Nom SepAlg
open scoped ProdAlg

namespace SSA.Std

example (l : ℕ) :
    SC.Pool.ValidRuns (modelD16 ℕ).Mt (thrD16 ℕ).sem (n5Post l) (fun _ => ∅) {l}
      (n5 l) (statePart (Heap.single l (Val.num 0))) ∧
    ¬ (modelD16 ℕ).Mt.SafeDRev (thrD16 ℕ).sem (n5Post l) (fun _ => ∅) {l}
      (n5 l) (statePart (Heap.single l (Val.num 0))) :=
  ⟨SC.Std.n5_validRuns (Finset.mem_singleton_self l), SC.Std.n5_not_safeD l {l}⟩

end SSA.Std
```

[H3](../../../Silmaril/SSA/KrishnaswamiRuns/Thread/PoolValidLe/Thms.lean)
is `SSA.SC.Pool.LeS.validRuns` (kernel name `SSA.Pool.LeSRev.validRuns`).
Given `c ≤ c'` and validity of `c'`, it proves validity of `c`.
`EquivS.validRuns_iff` uses both directions. The order already requires
**both** trees safe for arbitrary return values and the specified stop post.
The theorem also takes W1, a monotone stop post and the following return-post law.

For any two finite sets `D₁` and `D₂` containing the initial `D`,
if `e ∈ Post D₁` and `supp e ⊆ D₂`, then `e ∈ Post D₂`. Here `e`
includes the returned part. The sets need not be nested. An environment
`E.take` records an outbox entry in one more move. The order matches
that observation, but the matching run can know different names.
A fixed post satisfies the law immediately.

| [H4 examples](../../../Silmaril/SSA/KrishnaswamiRuns/Std/ValidNotSafe/Thms.lean) | Why validity and safety differ |
| --- | --- |
| N5, `n5_validRuns`, `n5_not_safeD` | The child receives the cell containing zero and stops. The parent joins, reads and returns. The post requires the same cell containing zero. Safety tests the continuation on every part satisfying the join annotation, including the cell containing one. Validity needs `l ∈ D`. Failure of safety holds for every `D`. |
| N7, `n7_equivS`, `n7_zero_safeD`, `n7_validRuns`, `n7_not_safeD` | At `emp` the child is bottom. It never stops, so no run passes the join. Returning one and returning zero after that join are equivalent in the pool order. Only the latter continuation meets the zero post in the safety test. No choice of a different resource is needed. |

The [SC client](../../../tests/ssa/krishnaswami/Runs.lean) transports the
zero post along N7’s equivalence. The [generic fork/join lemmas](../../../Silmaril/SSA/KrishnaswamiRuns/Thread/PoolValidEx/Thms.lean)
explain the two mechanisms. These examples concern partial validity.
See the [independent comparison of stop conditions](comparisons/run-validity-bridge.md)
before changing predicates.

## Local faults and pool simulations

[(T)](../../../Silmaril/SSA/KrishnaswamiRuns/Thread/PoolTrich/Thms.lean)
requires `FitsAt` and membership of the thread in the pool. It gives a
disjunction of bottom, local fault, wait, or a step allocating outside
`D ∪ supp z.1`. A wait can be a join on a running thread, acquisition
of a held lock, or a nonfaulting whole-state action with no outcome fresh
for `D`. `Waits.not_step` excludes fresh steps, and `waits_of_dead`
uses absence of local faults. The disjunction asserts no pairwise
exclusivity. The [RA-only client](../../../tests/ssa/krishnaswami/RunsLayer.lean)
uses it to obtain a step in a reachable state.

[O1](../../../Silmaril/SSA/KrishnaswamiRuns/Thread/PoolInv/Defs.lean)
uses `Pool.Sound`, meaning that every finitely reachable state fits,
has no local fault and knows enough names to support each live tree.
`GoodRev.sound` supplies this invariant. With W1, initial `Known` and
`Fits`, the [comparison client](../../../tests/ssa/krishnaswami/RunsCompatibility.lean)
proves equivalence to Silmaril’s [`Refinement.NoFault.Free`](comparisons/no-fault.md).

| Operation | Conditions and conclusion |
| --- | --- |
| [Frame](../../../Silmaril/SSA/KrishnaswamiRuns/Thread/PoolFrameRun/Thms.lean) | `frame_sim_of` and `unframe_sim_of` take `FrInv`. The instance `frInv_sound` uses `FrSound`, which also excludes a live stop at the distinguished thread. |
| [Split](../../../Silmaril/SSA/KrishnaswamiRuns/Thread/PoolBeside/Thms.lean) and [resume](../../../Silmaril/SSA/KrishnaswamiRuns/Thread/PoolResume/Thms.lean) | Under W1, `split_sim_sound` uses a joined pool relation with equal known sets and source soundness. `resume_split_sound` gives a weak simulation for the continuation. |
| [Replace](../../../Silmaril/SSA/KrishnaswamiRuns/Thread/PoolReplace/Thms.lean) | `ShowsLeS.replace` transfers `Ends`, `Covers`, `DivAt` and `Infs`. It needs W1, persistent actions, machine and assertion equivariance, no invention, support of the replacement, inclusion of known sets, thread membership, `Known`, `StopOk` and source `Sound`. |
| [Transfer stuckness](../../../Silmaril/SSA/KrishnaswamiRuns/Thread/PoolStuck/Thms.lean) | `ShowsLeS.replace_stuck` additionally needs `ShowsStuckS` and `Sound` of the **replaced** pool. `LeSRev.replace_stuck_via_sound` derives both invariants from goodness and the order’s safety evidence. |

## Transport to the atomic machine

[TR2](../../../Silmaril/SSA/KrishnaswamiRuns/RA/RelabelPool/Thms.lean)
relates whole release-acquire pools by `SSA.RAV.PRelab`. Thread IDs,
modes and locks agree. Each target tree relabels its source tree along
an action map `f` with bijective results. Forward steps preserve new
names, views and memory on the restricted machine. The reverse direction
uses injectivity on kinds and arguments to recover the source support.
With `M'.restrict f.withView = MR`, the two-way results cover faults,
exits with and without views, divergence, deadlock, `outR` and both
view-indexed triples.

[`Atomic.machG_restrict_inclG`](../../../Silmaril/SSA/KrishnaswamiRuns/RA/Atomic/GhostMach/Thms.lean)
identifies the restriction of the machine with CAS and ghost operations.
[`Atomic.inStageG`](../../../Silmaril/SSA/KrishnaswamiRuns/RA/Atomic/RelabelRuns/Defs.lean)
transports finitely supported standard trees, including ghost nodes.
The typed results derive finite support. They need `ActValid`, both
effect-replacement rules disabled at `false`, a closed standard
derivation in the stated mode, and initial heap entailment. Total
typing also requires the observation `obs ⊤ ∅` separated from the post.

[`outR_er_stage`](../../../Silmaril/SSA/KrishnaswamiRuns/RA/Atomic/RelabelRuns/Thms.lean)
compares a partially typed program and its erasure from a current view
and a framed memory whose owned part erases into the precondition.
It gives equal observations and excludes faults on both sides.
The [stage client](../../../tests/ssa/krishnaswami/RunsStage.lean) uses
`run_tripleTotal_er_stage` on a closed fork/join program. The total
triple excludes divergence and deadlock. TR2 transports programs from
the standard signature. It supplies no general typing rule for programs
that issue new CAS actions. See the [CAS clients](krishnaswami-cas-use.md).

## The six commits

Paths below are relative to `lean/SSA/` or `notes/concurrent/`.

| Commit | Source change |
| --- | --- |
| `cba28ebe` | `SC/Thread/PoolTrich.lean`, (T) in `refinement.md` §4.11 |
| `c4ad7a23` | `SC/Thread/PoolValidLe.lean`, H3 in `invariant-safety.md` §2 |
| `57b360fa` | `Generic/Thread/Relabel.lean`, `RA/RelabelPool.lean` and `RA/Atomic/{GhostMach,RelabelRuns}.lean`, transport in `ra/cas.md` §5.3 |
| `34b6049a` | `Generic/Machine/Run/Always.lean`, `Generic/Thread/PoolWeak.lean` and SC simulations, O1 in `refinement.md` §4.11 |
| `5bb084d5` | `ra/cas.md` and `ra/later.md` discuss the signature and remaining obligations. No Lean changes. |
| `5f29657e` | `SC/Thread/PoolValidEx.lean` and `SC/Std/ValidNotSafe.lean`, N5 and N7 in `invariant-safety.md` §§1.3, 4 |

The Git trees are `23fab7aca4d9adb9ac17ce2a01ddc5702823a85a` for
`lean/` and `f93208e2b2aafcb82b6af4d52fb225dd4ea4d0c2` for `notes/`.
Apply [delta-runs.tsv](delta-runs.tsv) over the
[preceding inventory](krishnaswami-validity.md#compare-the-five-commits).
Nine Lean files were added and twelve modified. The table also covers
the layout file, six changed notes and two unchanged roots with new imports.

Use the longest component prefix in [runs-names.tsv](runs-names.tsv)
before consulting earlier tables. Old `SSA.SC` aliases retain their meanings.
Five former `FrRel` members move to `FrRelOf` in the source. Silmaril’s
[`Pool.frRelSafe_iff_rev` and `Pool.fRelGood_iff_rev`](../../../Silmaril/SSA/KrishnaswamiRuns/Compatibility/Thms.lean)
relate the specialized predicates to the earlier ones. The second
conversion holds by reduction, so five unchanged `FRel` lemmas reuse
their earlier proofs. `SSA.SC.Std.ptAnyF` resolves to `SSA.Std.Fml.ptAnyF`.
The historical `SSA.Std.ptAnyF` remains available.

## Recheck

```sh
make check CHECK_TARGETS='+Silmaril.SSA.KrishnaswamiRuns.Thms +Silmaril.SSA.Refinement.NoFault.Bridge.Faults.Thms'
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiRuns.Thms
for name in Runs RunsStage RunsLayer RunsCompatibility; do
  lake env lean -DwarningAsError=true -DautoImplicit=false "tests/ssa/krishnaswami/$name.lean" || exit 1
done
lake env lean -DwarningAsError=true -DautoImplicit=false --run tests/ssa/krishnaswami/ClosureAudit.lean 718 \
  KrishnaswamiRuns KrishnaswamiValidity KrishnaswamiBridge KrishnaswamiMessage \
  KrishnaswamiCASUse KrishnaswamiProtocols KrishnaswamiCAS KrishnaswamiAtomic \
  KrishnaswamiMarked Krishnaswami599 Krishnaswami9BA KrishnaswamiB387 KrishnaswamiDec16 \
  KrishnaswamiRevised KrishnaswamiExtensions Krishnaswami
node tests/ssa/krishnaswami/check_docs.cjs
```

Comparison with Lean 4.34.0 covered 713 imports and 19,438 public types,
including 11,831 explicit theorems, and 2,891 definition values. There
are 251 new names and 18 revised targets. After translation, 2,157 types
and 453 values needed kernel definitional equality. The rest matched
structurally. The comparison excludes proof-term identity, private names
and generated helpers. The axiom audit includes private proofs.

All 708 source leaves are reachable. Required and additional leaf
counts are 358 and 59 for Generic, 25 and 47 for Models, 470 and 15
for SC, and 467 and 4 for RA. The only source constant used across
the intended layer boundaries is the shared
[codiagonal](krishnaswami-message.md#choose-a-layer-import).
Separate SC and RA imports resolved 3,295 and 2,902 required SC aliases.
