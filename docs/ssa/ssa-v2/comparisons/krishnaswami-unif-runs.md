# Changing the state of an SC loop on valid runs

**Neel Krishnaswami** proves the pool uniformity rules in *ssa-v2*,
`notes/concurrent/refinement.md` §4.15, stage 2, row 5, at
`e71045f52a7cb656dc32970dc2fde64ac5a110ec`. A map `τ` changes the
state passed to the next round of a loop. **Which way the bodies are
ordered matters.** Comparing the mapped loop to the original allows
`τ` to discard private names. The full rule in the other direction
has a name condition. The later [(F0) theorem](../krishnaswami-unif-left.md)
drops it for infinitely many marked moves after the loop thread leaves
the pool.

## Choose a direction

Write `L = c† a` and `R = c'† (τ a)` for the two loops. At a body
entry `x`, compare `B = Tree.bind (c x) (Tree.rmap τ)` with
`B' = c' (τ x)`. The map leaves exits unchanged. Supply the body
comparison at **every** reservation `D ⊇ sd` supporting `Tree.ret x`
and part `p` with `(x, p) ∈ J D`. Start the loop at any such entry.

| Body comparison | Loop conclusion | Rule in `SSA.Pool` | Additional hypotheses |
| --- | --- | --- | --- |
| `B' ≤ B` | `R ≤ L` | `LeRet.unif'_runs` | None |
| `B ≤ B'` | `L ≤ R` | `LeRet.unif_runs` | Source invariant and name condition below |
| `B ≃ B'` | `L ≃ R` | `EquivRet.unif_runs` | Same as for `L ≤ R` |

All three [rules][full] take [`UnifHypR`][hyp]. Both bodies and `τ`
have common finite support `sd`. Both invariants grow with `D`, and
`τ` takes `J D` into `J' D` at the same part. Each body is valid
on runs from its supported invariant entries. Feedback restores its
invariant, exits are unrestricted and the principal stop post is
empty. The machine hypotheses are W1, `PersAct` for each action,
equivariance, `NoInvent` and equivariance of formula interpretation.

For the last two rows, take `J = Machine.namesPost J₀`. This requires
membership in `J₀` and `supp p ⊆ D`. Permutations fixing `sd` preserve
`J₀`. The condition `KeepsNames sd J₀ τ` requires, on `J₀`,

```text
supp x ⊆ sd ∪ supp (τ x) ∪ supp p
```

Thus a name absent from the image may still be in the fixed support
or the part. The [worked client][client] maps a named entry to a unit
tag, feeds back once and exits. With empty `sd`, unrestricted states
and the empty part, it proves that `KeepsNames` fails. The finite
forward and full reverse rules still apply. Restrict the source
states to that entry and its successor, and put the entry name in
`sd`. The same loops now satisfy the hypotheses for mutual refinement.
The example gives no counterexample to forward refinement.

## What the proof transfers

[`LeRet`][order] gives validity of both loops and five observations.
[`showsFin_unif_runs` and `showsFin_unif'_runs`][finite] transfer
completed runs and reachable observer states in their respective
directions. Both use the [sequencing rule](run-cong-bind.md) to compare
finite rounds. Possible joint deadlock at an observer state also
transfers by a finite cutoff. Forward, continue with `c'†` at the
mapped state. In reverse, cut both loops at `⊥` and use
`stuck_botCut` to recover deadlock of the uncut loop.

The [full proof][proof] uses the [related-state loop rules][loops]
for autonomous divergence at the same observer state and for infinitely
many marked moves. In `UnifHypR.loopHyp'`, the left map is `id`, so
it keeps names automatically. The Lean statement uses `K₀ = Set.univ`
here, despite the `J'` in the note's summary table. Membership on
the left follows from equality of images and the invariant map
`hτJ`. Forward, `UnifHypR.loopHyp` takes `K₀ = J₀` and the left map
is `τ`. This is where the proof uses `KeepsNames`.

Row 5 assumes the invariant map explicitly. These two modules do
not derive it from run-valid typing of a label or prove unrestricted
syntactic `fix-unif`. The [base §1.9 existential rule][existential]
asks whether a label equation remains **derivable** when a witness
is hidden in its entry record. Pool refinement under a feedback map
does not establish that rule.

## Imports and checks

The [two-module header][root] includes Krishnaswami's
`lean/SSA/SC/Thread/PoolUnifRuns.lean` and `PoolUnifR.lean`.
For stage 2 alone, import
`Silmaril.SSA.KrishnaswamiUnifRuns.Thread.PoolUnifRuns.Thms`.
For rounds, cutoffs and the two finite observations, use its
`PoolUnifRuns.Finite.Thms` submodule.

```lean
module
import Silmaril.SSA.KrishnaswamiUnifRuns.Thms

#check SSA.SC.Pool.LeRet.unif'_runs
#check SSA.SC.Pool.LeRet.unif_runs
#check SSA.SC.Pool.EquivRet.unif_runs
#check SSA.SC.Pool.UnifHyp.runs
#check SSA.SC.Pool.LeRet.unif
```

Silmaril adapted the module layout and names and wrote the client on
2026-12-17. See the [notice][credit], [file hashes](../delta-unif-runs.tsv)
relative to `5681a2c5`, and [26 public names](../unif-runs-names.tsv).
The 18 additions live in `SSA.Pool`. The previous `UnifHyp` is
`SSA.Pool.UnifHypRev`, and its new `.runs` theorem converts threadwise
safety of the bodies to validity on runs. The seven [revised stage 1
proofs][stage] live in `SSA.UnifRuns.SC.Pool`. Their earlier declarations
in `SSA.Pool` remain intact. The moved `stuck_botCut` reuses its
[earlier proof][moved]. The client checks all 26 source spellings
under `SSA.SC.Pool`, their owners and the unchanged stage 1 types.

Run from the repository root with the pinned toolchain.

```sh
p=Silmaril.SSA.KrishnaswamiUnifRuns.Thms
s=Silmaril.SSA.KrishnaswamiDec16
make check CHECK_TARGETS="+$p +$s.Std.HeapAlongSteps.Thms +$s.Std.Thr.Thms +$s.Conc.Mach.Thms +Silmaril.SSA.Krishnaswami.Run.Sim.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/UnifRuns.lean
lake env leanchecker --fresh "$p"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 2 KrishnaswamiUnifRuns
node tests/ssa/krishnaswami/check_docs.cjs
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md#loop-uniformity-on-valid-runs
[root]: ../../../../Silmaril/SSA/KrishnaswamiUnifRuns/Thms.lean
[hyp]: ../../../../Silmaril/SSA/KrishnaswamiUnifRuns/Thread/PoolUnifRuns/Defs.lean
[full]: ../../../../Silmaril/SSA/KrishnaswamiUnifRuns/Thread/PoolUnifRuns/Thms.lean
[finite]: ../../../../Silmaril/SSA/KrishnaswamiUnifRuns/Thread/PoolUnifRuns/Finite/Thms.lean
[order]: ../../../../Silmaril/SSA/KrishnaswamiRunSafety/Thread/PoolLeR/Defs.lean
[stage]: ../../../../Silmaril/SSA/KrishnaswamiUnifRuns/Thread/PoolUnifR/Thms.lean
[moved]: ../../../../Silmaril/Proofs/SSA/KrishnaswamiPoolContexts/Thread/PoolUnifR.lean
[proof]: ../../../../Silmaril/Proofs/SSA/KrishnaswamiUnifRuns/Thread/PoolUnifRuns/Full.lean
[client]: ../../../../tests/ssa/krishnaswami/UnifRuns.lean
[loops]: krishnaswami-loop-runs.md
[existential]: ../release.md#base-19-record-equations
