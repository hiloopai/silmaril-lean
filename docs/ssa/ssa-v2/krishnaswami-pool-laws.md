# Neel Krishnaswami’s laws for valid SSA pool runs

**Neel Krishnaswami** wrote *ssa-v2* and these proofs, published with his
permission. This cut is `0073283811a26494f0d9949b79fb87b73d97a6fe`
(16 December 2026). It includes `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`.
The [notice](../../../NOTICES/KrishnaswamiSSA/README.md) credits the
original pin `80df7eaef18731316a51ccf036a32b6eb662b033` and its sources.
Silmaril supplied the layout, name maps and clients. The
[preceding release](krishnaswami-runs.md) and all earlier Lean APIs remain available.
See [the calculus over interpretations](krishnaswami-syntax.md) for the next revision.

Import [`Silmaril.SSA.KrishnaswamiPoolLaws.Thms`](../../../Silmaril/SSA/KrishnaswamiPoolLaws/Thms.lean)
or the `SC.Thms` layer for the laws below. The kernel names in the
table are relative to `SSA.Pool`. SC also exports them under `SSA.SC.Pool`.

## Frame a triple that fails coinductive safety

The [N5 example](krishnaswami-runs.md#validity-and-the-pool-order)
returns the original cell in every result. Its join annotation admits
other cell values, so it fails `SafeDRev` for that post. **The frame
rule still applies.** Here `hj` witnesses compatibility of the original
part with an arbitrary frame `f`. The new post returns the frame as well.

```lean
module

import Silmaril.SSA.KrishnaswamiPoolLaws.SC.Thms

/-! Use Neel Krishnaswami’s frame rule on N5, which fails safety for this post. -/

open SSA Nom SepAlg
open scoped ProdAlg

namespace SSA.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

example {l : 𝔸} {D : Finset 𝔸} (hl : l ∈ D)
    {f pf : Part 𝔸 (Heap 𝔸) (Fml 𝔸)}
    (hj : Join (statePart (Heap.single l (Val.num 0))) f pf) :
    SC.Pool.ValidRuns (modelD16 𝔸).Mt (thrD16 𝔸).sem
      (Machine.framePostD (n5Post l) f) (fun _ => ∅) D (n5 l) pf :=
  SC.Pool.ValidRuns.frame Heap.w1 (thrD16 𝔸).sem_smul (SC.Std.n5_validRuns hl) hj

end SSA.Std
```

## Which rules apply?

All four rules use W1. [Run validity](krishnaswami-validity.md#h2-gives-validity-on-pool-runs)
is partial and tests the distinguished thread at a **live stop**.
The laws concern finite reachable states and give no termination or fairness guarantee.
See [stop guarantees under open refinement](comparisons/stop-transfer.md)
for the separate question of transferring a stop post between trees.

| Rule | Statement and extra hypotheses |
| --- | --- |
| [J0, `validRuns_iff_valid`](../../../Silmaril/SSA/KrishnaswamiPoolLaws/Thread/PoolValidInv/Thms.lean) | Tree support and `Valid` at every admissible start characterize `ValidRuns`. A start quantifies over a nominal environment, a larger known set, table, ID and optional token, with `Start`, `StopOk` and `Fits`. `Valid` maintains both `Ok` and `OkAt` through pool steps and environment moves. |
| [J1, `ValidRuns.frame`](../../../Silmaril/SSA/KrishnaswamiPoolLaws/Thread/PoolValidFrame/Thms.lean) | Takes equivariant formula semantics, an **empty stop post** and a join with the frame. The return post may depend on the known names. No return-post monotonicity is needed. |
| [J3, `ValidRuns.fork`](../../../Silmaril/SSA/KrishnaswamiPoolLaws/Thread/PoolValidFork/Thms.lean) | Takes persistent actions, machine and formula equivariance, no invention, tree support, precision of the transfer formula `P` and existence of a split with a child part in `P`. For **every** fresh ID and admissible split the child must validate an empty return post and stop in `sem Qf`. For every join of the remainder with the new handle, the parent must validate the requested posts. Both know the fresh ID. |
| [J5, `ValidRuns.forget`](../../../Silmaril/SSA/KrishnaswamiPoolLaws/Thread/PoolValidForget/Thms.lean) | Shrinks `D ∪ s` to `D`. Takes machine and formula equivariance and support of the tree by `D`. Both posts must pull back along each permutation fixing `D`, from the permuted known set enlarged by `s`. For fixed posts, `forget_const` asks that `D` support both sets. |

The [fork and forgetting client](../../../tests/ssa/krishnaswami/PoolLawsFork.lean)
uses H2 only on the child. Its second example combines J5 and J0 to
derive soundness and the distinguished thread’s obligations at a reachable state.

## Union and synchronization

[`Both.sound`](../../../Silmaril/SSA/KrishnaswamiPoolLaws/Thread/PoolUnion/Thms.lean)
combines two compatible readings of a split pool with the other side
in the environment. Each side carries an invariant along its runs
implying `Ok`. With W1, `Both.tr` and `Both.reach` propagate the two
readings together, including the allocation of new thread IDs.

[`ValidRuns.sound_two`](../../../Silmaril/SSA/KrishnaswamiPoolLaws/Thread/PoolFork/Thms.lean)
specializes this to two valid starts with compatible tokens, a known
fitting state, no other live threads and an empty outbox. It has the
machine and equivariance premises of J3. `ShowsLeS.poolLe₂_valid`
replaces two **distinct** threads in order. It needs the observation
comparisons, soundness of the original pool, validity for the **first
replacement and the second original**, and support of the second
replacement. The validity witnesses justify the intermediate pool.

[`SyncM.poolLe`](../../../Silmaril/SSA/KrishnaswamiPoolLaws/Thread/PoolSync/Thms.lean)
compares pools with different continuations. `GoodM` allows each
thread of the common pool either to have the structural form `IsInl`
or to be safe. Only a right result selects a continuation. The theorem
requires a monotone right-result post, an observation comparison and
target support at every such result, plus the machine laws, initial
`Known`, source `Sound`, a known distinguished ID and `StopOk`.
The conclusion is `PoolLe`. It gives no extra stuckness clause.
For the five-observation order, see Silmaril’s independent proof about
[reordering a local prefix across a fork](comparisons/reorder.md).
Related comparisons cover [joint deadlock in program contexts](comparisons/context-order.md)
and [scheduler adequacy](comparisons/scheduler-adequacy.md).

## Source and migration

| Commits | What changed |
| --- | --- |
| `8f5d739e`, `2ab8fe9a` | Notes on the atomic machine and fork. |
| `2fc26ea9` | J0 and J1 in `lean/SSA/SC/Thread/PoolValid{Inv,Frame}.lean`. |
| `45b55ec4` | Decision 68 in `notes/concurrent/ra/{cas,later}.md`. |
| `6d88238a`, `865fa836` | Split steps and moves, union, two-thread replacement and J3. |
| `6fa3d416`, `00732838` | J5 and the weaker synchronization invariant in `PoolSync.lean`. |

See `notes/concurrent/invariant-safety.md` §4 and `refinement.md` §4.11.
Decision 68 restricts observation to the heap. The proposed `NoCell`
premise says that dropping protocol cells preserves membership in
each observation predicate. This cut contains the decision in the notes
and adds no Lean observation rule or CAS typing rule.
For the non-atomic model at this revision, see the [closed-program SC to RA safety theorem](comparisons/closed-over.md).

The Git trees are `490ac7a6bf6bfef484ae40d6109a3a83cc25b5d0`
for `lean/` and `6f286fe6cc018bae1089598cc479f319e6132a30` for
`notes/`. [delta-pool-laws.tsv](delta-pool-laws.tsv) extends the
[earlier inventory](krishnaswami-runs.md#the-six-commits) with five
new and five revised Lean files, the layout, six notes and four
unchanged roots with new headers. Use the longest matching prefix in
[pool-laws-names.tsv](pool-laws-names.tsv) first. The nine members
that went from `Sync` to `SyncM` in the source keep their earlier
versions as well. Use `SyncStM` and `sync_untilM` for the new relation.

## Recheck

```sh
make check CHECK_TARGETS='+Silmaril.SSA.KrishnaswamiPoolLaws.Thms'
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiPoolLaws.Thms
for name in PoolLaws PoolLawsFork; do
  lake env lean -DwarningAsError=true -DautoImplicit=false "tests/ssa/krishnaswami/$name.lean" || exit 1
done
lake env lean -DwarningAsError=true -DautoImplicit=false --run tests/ssa/krishnaswami/ClosureAudit.lean 723 \
  KrishnaswamiPoolLaws KrishnaswamiRuns KrishnaswamiValidity KrishnaswamiBridge KrishnaswamiMessage \
  KrishnaswamiCASUse KrishnaswamiProtocols KrishnaswamiCAS KrishnaswamiAtomic KrishnaswamiMarked \
  Krishnaswami599 Krishnaswami9BA KrishnaswamiB387 KrishnaswamiDec16 KrishnaswamiRevised \
  KrishnaswamiExtensions Krishnaswami
node tests/ssa/krishnaswami/check_docs.cjs
```

All 718 imports, 19,510 public types (11,881 explicit theorems)
and 2,896 definition values matched after translation. Kernel
definitional equality settled 2,172 types and 453 values. There
are 81 new names and eight revised targets. The comparison excludes
proof-term identity, private names and generated helpers. The
transitive axiom audit includes private proofs. Separate SC and RA
imports resolved 3,367 and 2,958 required SC names respectively.

For the independent rules on runs, see [framing and forgetting known names](comparisons/structural-order.md).
