# Deterministic choice on SC runs

[**Neel Krishnaswami**][credit] asks when a program that absorbs a
choice can be identified with the other branch. In *ssa-v2*,
`notes/concurrent/invariant-safety.md` §7.11 and §7.12 distinguish
this rule of equality from preserving the deterministic effect
through [sequencing](deterministic-sequencing.md) and
[feedback](deterministic-loops.md).

**[Silmaril proves the exact condition][api]** for the full standard
heap, including threaded upper programs and arbitrary semantic
premises. No derivation, additional test of the program, or restriction
on the rule flag is needed.

```lean
module
import Silmaril.SSA.RunEffects.DetChoice.Thms

open SSA SSA.Designated.SC.Std

example {A : Type} [DecidableEq A] [Infinite A] :
    (poolEqRuns A).DetSoundOrder :=
  RunEffects.DetChoice.standard
```

## When can a choice be cancelled?

Write `r ⊔ u` for `CTm.choice r u`. The equations use the SC pool
equality on runs, at the same precondition and exit contract. If
`u` has total-mode safety and the deterministic effect on runs, then
**`r ⊔ u = u` if and only if `r = u`**. The total triple and effect
of `u` can use a different exit contract. The proof needs no syntactic
locality of either branch. In particular, `u` may fork and join.

| Declaration in `SSA.RunEffects.DetChoice` | Premises and result |
| --- | --- |
| `no_div` | The total region triple rules out autonomous divergence after any finite interaction, in any model. |
| `choice_iff_of_no_div` | Pointwise `Pool.DetR` and absence of autonomous divergence for `u` suffice for the equivalence. Both effect annotations and the total triple can be omitted. |
| `choice_iff` | Use total-mode safety and `CEffRegR` with the deterministic tag for `u`. |
| `pool`, `standard` | Supply the author's original `EqSemRuns.DetSoundOrder` at pool equality for general designated models and the standard heap respectively. |
| `soundOrder` | Supply all three determinacy premises to the author's standard induction on judgments. |

The general choice results use W1 (support of joins), equivariance,
no invention of names, locality of all base actions and I0 (a step
never returns `some ∅`). The heap satisfies these laws. The
[worked example][test] uses the fork/join that passes an owned cell to
a child and takes it back. Its total triple at the wide post and all
three run effects hold [even though its total read-only typing cannot
be derived](comparisons/total-invariant-on-runs.md).

## Proof and attribution

1. [Choice absorption](comparisons/run-cong-choice.md) gives validity
   of both branches at the requested post and the forward comparison
   `r ≤ u`.
2. Krishnaswami's [nondivergence theorem][tot] applies to the total
   triple of `u` at any level and lockset allowed by the input token.
   Such a pair always exists. The theorem uses decreasing ordinal
   stages of the live threads and allows arbitrary observer moves.
3. The author's `DetR.nbR` rules out joint deadlock under I0. This
   step concerns the tree, so no promise about nonblocking at the
   exits is required. Together the two exclusions give open progress.
4. [Rigidity at the original reservation][rigid] gives `u ≤ r`.
   It permits extra names in a deterministic witness and handles
   parts with no fitting start. Both comparisons and the original
   exit triples give equality.

Krishnaswami states [the premise][statement] in
`lean/SSA/SC/Conc/SoundRunsOrder.lean` at
`91606423ed9193770e48350c67aa21fd6071f21c` and sketches the argument
at `26b65f27bbb41acd9277548fd81c824699bcaaa2`. His proof of
`Machine.SafeDTot.not_divAt` is in `lean/SSA/SC/Thread/PoolTotDiv.lean`
at `3a3081d7765744e3923f6407a11dfff9a05bec73`.
The public port also exports it as `Machine.SafeDTotRev.not_divAt`.
It needs neither an initial fit nor a witness of a fitting start.
The choice equivalence and the adapters here are independent
Silmaril proofs. They use the author's [order on valid runs][sound].
The earlier [segment-based premise](comparisons/run-determinacy.md)
and the [per-application rule](comparisons/run-effect-rules.md)
remain available. [Soundness for derivable judgments](comparisons/standard-semorder.md)
uses a different argument. Here the premise holds even at semantic
inputs beyond the derivable ones.

## Limits

The result concerns pool equality and the original `Pool.DetR`,
which bounds a tree by a single deterministic model tree.
In §7.13 at `4bbdd91b34c43309239c59e0f09b17ada8e66c20`,
Krishnaswami proposes closing this effect under sequencing and
loops. He implements that reading under the same name in
`lean/SSA/SC/Thread/EffR.lean` at
`4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1`. The statements
here use the earlier effect and rule from `91606423`.

A divergent deterministic upper
branch can [absorb a strictly smaller program](comparisons/divergent-choice.md).
Total-mode safety alone also permits waits. The choice proof uses
determinacy to handle progress. The `soundOrder` client leaves the
rule-gated premises `SatOrder`, `Unif` and total `RoInvAtR` explicit.
It makes no assertion of unrestricted total read-only invariance.

## Reproduce

```sh
m=Silmaril.SSA.RunEffects.DetChoice.Thms
lake build --wfail "+$m" +Silmaril.SSA.RunEffectInvariant.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/run-effects/DetChoice.lean
lake env leanchecker --fresh "$m"
make check CHECK_TARGETS="+$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[credit]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/RunEffects/DetChoice/Thms.lean
[statement]: ../../../Silmaril/SSA/KrishnaswamiSoundRuns/Conc/SoundRunsOrder/Defs.lean
[tot]: ../../../Silmaril/SSA/KrishnaswamiPoolRunsTot/Thread/PoolTotDiv/Thms.lean
[rigid]: ../../../Silmaril/SSA/RunEffects/Reservation/Thms.lean
[sound]: comparisons/krishnaswami-sound-runs.md
[test]: ../../../tests/ssa/run-effects/DetChoice.lean
