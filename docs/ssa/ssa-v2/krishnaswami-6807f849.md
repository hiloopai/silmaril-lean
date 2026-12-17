# Which runs transfer to the merged SC pool?

[Neel Krishnaswami][notice] proves how to match a pool step across a
liberal observer in *ssa-v2*, `notes/concurrent/refinement.md` §4.15.
**Autonomous divergence transfers at states related by `LibJoinX`.**
Silmaril’s [Lean example][div] derives this from two of his theorems.
**The unrestricted observer-move claim fails.** Silmaril
[formalizes Krishnaswami’s counterexample](liberal-join-counterexample.md)
to `LibJoinOk` on the standard SC heap.

Use the permanent [`Silmaril.SSA.Krishnaswami6807f849.Thms`][root]
for both the intermediate and final editions. It includes the
[preceding import](krishnaswami-2e3b0cdc.md) and
[Krishnaswami’s theorems with their exact hypotheses](krishnaswami-liberal-join.md).
The [current import][current] also exposes them.
The [113-rule soundness theorems](krishnaswami-4648594c.md#two-routes-from-an-equation-to-both-schedulers)
and their restrictions on unrestricted loop uniformity are unchanged.

## Why the divergence proof avoids the failed move

For a system `S`, `S.Div v` means that pool steps can continue forever
or reach a thread at bottom. A witness gives a set of states containing
`v`. Each state in the set has a bottom thread or a step to another
state in the set.

The example takes exactly the five assumptions of `libJoinX_step`
and two related states. The assumptions are `W1`, an equivariant
machine, no invention of names, equivariant formula semantics and a
named observer. The liberal observer uses the marking `fun _ => False`,
as in `libJoinX_step`. Given `Div` beside this observer, take all
states beside the original observer that are related to some state
in the witness set. The permutation and merged pool can vary.

- `libJoin_atBot` transfers the bottom thread using `LibJoin` alone.
- `libJoinX_step` matches the step and places the successor in this
  new set. It uses the additional support and private-ID conditions.

This proves `Div` at the given merged state. It needs **no observer
move hypothesis**. It does not construct the initial relation, cover
interleaved observer moves, or show that the two loops in the
uniformity rule have the same divergence behavior.

In [`Sys.live`](krishnaswami-liberal-join.md#counting-steps) a step
can also count as a marked move. Finite reachability is unchanged.
An infinite live run can have no marked move at all in the original
system. The SC backward theorem in this edition still uses ordinary
marked infinitude.

## What remains for uniformity at 6807f849

**Before resumption.** `PreStart.backStart` obtains the entry
conditions from `PreStart`, the first continuation and the fit,
freshness and knowledge hypotheses. `BackStart.target_ok` identifies
the exact renamed target pool and proves `LibOk` with the additional
outbox separation. Establishing `PreStart` along the prefix and
obtaining `Start` for the next round are separate obligations.
Silmaril [discharges the standard heap laws](standard-lazy-back.md)
given a named observer and an equivariant result map.

**Forward simulation (S5).** In the [author’s counterexample](krishnaswami-liberal-join.md#the-boundary-of-the-liberal-merge),
the outer pool cannot see a private handle. A stop with no table
entry appears to consume just a run token. In the merged pool the
handle is visible, so the resource equation for `EAct.gone` fails.
Krishnaswami gives the example in prose. Silmaril’s
[`not_libJoinOk`](liberal-join-counterexample.md) refutes the
original proposition for a named observer with either choice
of mark. The additional clauses of `LibJoinX` hold. Even an
unmarked move cannot be matched by a step, since a step leaves
the base observer in its old state. The source is unreachable
from any plain `LibSt.start` of this observer. The counterexample
leaves standard `Unif` open.

**Successive rounds.** A valid simulation of observer moves,
partial equivariance, the [two guards for S3](krishnaswami-2e3b0cdc.md#where-the-guards-matter),
progress under general markings and the construction of a sequence
of rounds remain open at this pin. The conditional divergence
transfer above covers the pool steps of one merge only.

## How to choose the invariant

[The revision table][pins] separates two Lean trees. In the first,
`e9f37eae` and `dd41cec8` have the same Lean code. The 50-field
`SSA.V292a0645.SC.Pool.BackInv` is still in use. At `6807f849`
the new invariant has 47 fields. Three names survive as theorems.
`seenG` and `seenEnv` follow from `libFix`. `seenD` now needs
a proof that the known names support the lazy state.
[Silmaril’s comparison](krishnaswami-liberal-join.md#which-invariant-to-use)
identifies the exact additional condition for recovering the
earlier invariant.

Three new lemmas in the [intermediate map](liberal-join-dd41cec8-names.tsv)
take the 50-field invariant. Select `SSA.Vdd41cec8.SC.Pool` for
`BackInv.fix_own`, `BackInv.park_sub` and `target_supports`.
Silmaril supplies short proofs of these intermediate statements.
Under `SSA.V6807f849.SC.Pool` those three take the 47-field invariant.
Use the [final map](liberal-join-names.tsv) for the other names at
`6807f849`. Neither edition changes the guarded observer.

## Verify the cumulative import

| Author revision | Source modules | Distinct public names with source locations | Definition values |
| --- | ---: | ---: | ---: |
| `dd41cec8` | 958 | 21,075 | 3,316 |
| `6807f849` | 960 | 21,141 | 3,318 |

The first edition adds 116 names. The second adds 66. The constructor
of `BackInv` and the type of `BackInv.seenD` change directly.
A further 102 names depend on these changes, including 21 in seven
files whose text did not change. Substituting the three later
lemmas in the intermediate map [fails at those three statements][control].

Both [comparisons][audit] check all occurrences, 228 generated rule
declarations and 415 further dependencies. They compare translated
expressions, including definition values and constructor data, under
the [stated limits][limits]. The import exposes 3,296 theorem headers
in 115 families. Replay and the axiom audit check the proofs.

```bash
m=Silmaril.SSA.Krishnaswami6807f849.Thms
lake build --wfail "+$m" +Silmaril.SSA.KrishnaswamiCurrent.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/cumulative/LiberalDiv.lean
lake env lean --run tests/ssa/cumulative/Closure.lean joint-6807f849
lake env leanchecker --fresh "$m"
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[current]: ../../../Silmaril/SSA/KrishnaswamiCurrent/Thms.lean
[root]: ../../../Silmaril/SSA/Krishnaswami6807f849/Thms.lean
[div]: ../../../tests/ssa/cumulative/LiberalDiv.lean
[pins]: ../../../tests/ssa/cumulative/liberal-pins.tsv
[audit]: ../../../tests/ssa/cumulative/README.md
[limits]: ../../../tests/ssa/cumulative/README.md#limits
[control]: ../../../tests/ssa/cumulative/README.md#can-the-later-invariant-replace-the-earlier-one
