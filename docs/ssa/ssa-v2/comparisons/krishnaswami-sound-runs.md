# Neel Krishnaswami’s soundness on runs

[**Neel Krishnaswami**][credit] proves typing and equation soundness
together for concurrent SSA. In the second induction, a derivation of
an inner equation supplies the refinement needed to transfer the
effect of one side to the other. **No separate hypothesis about all
derivable inner equations is needed for the pool instance.**

Krishnaswami describes the result in *ssa-v2*, `notes/concurrent/refinement.md` §4.15 and
`notes/concurrent/invariant-safety.md` §7. The first three modules below
are from `bef04c9a2dff898a97acce06c42bdf1cdf917c57`. They are unchanged
at `91606423ed9193770e48350c67aa21fd6071f21c`, which adds the last three.
Krishnaswami wrote both inductions and their specializations. Silmaril
split the public headers from the proofs, adapted names to the common
library, and added the clients on 17 December 2026.

For the later induction with a choice of total safety relation, see
[Which total relation does soundness use?](../krishnaswami-sound-in.md).

## Proof index

Import [`Silmaril.SSA.KrishnaswamiSoundRuns.Thms`][root] or one of
the six headers. The [file index][files] gives the relative source
paths and SHA-256 digests. The [name index][names] maps all 52 original
spellings to kernel declarations. The generic methods below are
available as `SSA.Ref.CDerOn.*`.

| Source under `lean/SSA/` | Main API | Conclusion |
| --- | --- | --- |
| [SC/Conc/SoundEqRuns][eq] | `soundInRuns`, `soundOnRuns`, `validOnRuns` | Moded safety, a parametric effect interpretation `Es`, and equations in `E b`. With both inner effect-replacement rules disabled, validity needs no equality model. |
| [SC/Conc/SoundPoolRuns][pool] | `sem_pool_runs`, `leRet_eqReg_runs`, `leRet_eqLab_runs` | Pool equality at both flags. The pointwise projections allow inner effect replacement given `KeepsEff Es`. |
| [RA/SafetyInstRuns][ra] | `sound_ra_runs`, `rsafe_ty_runs` | RA safety for typings, parametric effects and SC equations. The RA interpretation supplies read-only invariance. |
| [SC/Conc/SoundRunsOrder][order] | `soundInOrder`, `soundOrder`, `sem_pool_order` | Concurrent safety, run effects and equations in one induction. `reg_order`, `regT_order`, `lab_order` and `eqReg_pool_order` project individual conclusions. |
| [SC/Std/SoundRunsOrder][std] | `SSA.SC.Std.CDerOn.soundOrder_std`, `SSA.SC.Std.CEq.sound_std_order` | The standard heap and pool equality at both flags, subject to the six premises below. |
| [RA/SafetyInstOrder][rao] | `sound_ra_order`, `rsafe_ty_order`, `SSA.RAV.sound_ra_order_std` | RA safety for typings with SC run effects and equations. This instance excludes `roInv` at both flags. |

## Which hypotheses remain?

Both inductions use the revised `SSA.RunOrder.Ref.CDerOn` and
`CLaw`, designated judgments and the specified safety interface at
`Sg.lift`. Partial SC typings use validity on runs. Total typings
retain total safety. [Krishnaswami’s pool rank proof](krishnaswami-pool-total.md)
rules out autonomous divergence after any finite prefix. In RA, `RSafe` is extracted only for `j.IsTy`.
The equations in these instances are interpreted on the SC machine.

* [The first induction][first] takes W1, equivariance, no invention,
  locality, valid specifications and effect generators. Its equality
  obligations depend on which rules are enabled. In particular,
  `sem_pool_runs` excludes inner effect replacement while
  `soundOnRuns` takes the conditional `KeepsEff Es` premise.
* [The second induction][second] uses valid primitive effects, I0
  (no step is `some ∅`) and [determinacy for sequencing and loops][gen].
  Its inner equation premise is `(E false).InOrder`. The pool supplies
  this by projection and [name-preserving uniformity][unif] by
  `pool_unifN`. SC partial read-only invariance follows from
  `scRuns_roInvAtR`, with the lockset condition in the typing rule.
* At the specified revision `soundOrder_std` still takes **`DetSeq`
  and `DetLoop` unconditionally**. Four further premises are gated
  by the enabled rules at each flag. They are law satisfaction (`SatOrder`),
  `DetSoundOrder`, unrestricted `Unif` and total-mode
  `RoInvAtR .tot`. These are hypotheses of the released theorem.

On the standard heap, [`SSA.RunEffects.DetSeq.standard`][seq] and
[`SSA.RunEffects.DetLoop.standard`][loop] supply both composition
premises. [Krishnaswami’s typed fork/join
counterexample][g1] refutes unrestricted total-mode `RoInvAtR`. Thus
the displayed pool theorem cannot be applied to a rule set enabling
`roInv` on that heap. See also the [independent transfer proof][independent]
for the revised standard calculus.

## Use both determinacy proofs

Silmaril’s [standard heap examples][examples] apply Krishnaswami’s
induction for any infinite name type with decidable equality. Import
`Silmaril.SSA.RunEffects.StandardExamples.Thms` and open
`SSA.RunEffects.StandardExamples`.

* `sc d` interprets the derived judgment on runs. `ra ty d` gives
  release-acquire safety when `ty` proves that the judgment is a typing.
  Neither client takes a determinacy hypothesis.
* The [example rules][rules] exclude `.law`, `.det`, `.fixUnif` and
  `.roInv` at both flags. They allow both inner effect replacements
  and `.fixUnifN`. The deterministic **effect** remains available.
  The excluded `.det` **equation rule** has its own choice-absorption
  premise, `DetSoundOrder`.
* In `exitLoop t` the body selects `t` from the pair of entry and
  recursive labels. `unfoldExit` derives equality to `t` by unfolding
  and projection. `underSlet` lifts it through a label binding at
  either flag. `transfer` uses flag `false` to give the region with
  the loop any effect derived for the region without it.

The [worked return][standard-client] starts with `Fx.none` and recovers
`Fx.one` under a precondition satisfied by every input. It checks SC
validity, the stronger effect and RA safety. It exhibits a fitting
observer for the empty heap and extracts the pool predicate `DetR`
there. Krishnaswami’s [permutation theorem][perm] transports this
predicate when the known names, tree and owned part are renamed together.

```sh
m=Silmaril.SSA.RunEffects.StandardExamples.Thms
lake build --wfail "+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/StandardSoundRuns.lean
lake env leanchecker --fresh "$m"
```

## Check the release

A separate elaboration of the six unsplit, digest-checked files against
the public dependencies matched all 52 signatures and 56 bodies,
including four generated matchers. The comparison renamed implementation
constants and checked the references in the 27 forwarding theorems.

The [client][client] derives the first projection of a pair of labels,
compares it with the original label at both flags, and extracts RA
safety for a restricted set of rules. The first equation uses no
determinacy assumption. The order clients supply `DetSeq` and `DetLoop`.

```sh
m=Silmaril.SSA.KrishnaswamiSoundRuns.Thms
lake build --wfail "+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/AuthorSoundRuns.lean
make check CHECK_TARGETS="+$m"
lake env leanchecker --fresh "$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[files]: ../delta-sound-runs.tsv
[names]: ../sound-runs-names.tsv
[root]: ../../../../Silmaril/SSA/KrishnaswamiSoundRuns/Thms.lean
[eq]: ../../../../Silmaril/SSA/KrishnaswamiSoundRuns/Conc/SoundEqRuns/Thms.lean
[pool]: ../../../../Silmaril/SSA/KrishnaswamiSoundRuns/Conc/SoundPoolRuns/Thms.lean
[ra]: ../../../../Silmaril/SSA/KrishnaswamiSoundRuns/RA/SafetyInstRuns/Thms.lean
[order]: ../../../../Silmaril/SSA/KrishnaswamiSoundRuns/Conc/SoundRunsOrder/Thms.lean
[std]: ../../../../Silmaril/SSA/KrishnaswamiSoundRuns/Std/SoundRunsOrder/Thms.lean
[rao]: ../../../../Silmaril/SSA/KrishnaswamiSoundRuns/RA/SafetyInstOrder/Thms.lean
[first]: ../../../../Silmaril/Proofs/SSA/KrishnaswamiSoundRuns/Conc/SoundEqRuns.lean
[second]: ../../../../Silmaril/Proofs/SSA/KrishnaswamiSoundRuns/Conc/SoundRunsOrder.lean
[gen]: krishnaswami-effect-gen.md
[unif]: krishnaswami-fix-unif-runs.md
[independent]: run-effect-sound.md
[client]: ../../../../tests/ssa/krishnaswami/AuthorSoundRuns.lean
[seq]: ../deterministic-sequencing.md
[loop]: ../deterministic-loops.md
[perm]: krishnaswami-perm-runs.md
[examples]: ../../../../Silmaril/SSA/RunEffects/StandardExamples/Thms.lean
[rules]: ../../../../Silmaril/SSA/RunEffects/StandardExamples/Defs.lean
[standard-client]: ../../../../tests/ssa/krishnaswami/StandardSoundRuns.lean
[g1]: total-invariant-on-runs.md

For the choice of total safety relation, see [the generic induction at 8360033b](../krishnaswami-sound-in.md).
