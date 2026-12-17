# Standard pool laws and the effect of a hidden thread

Import [`Silmaril.SSA.KrishnaswamiForkRuns.Std.SoundRunsOrderLaws.Thms`][laws].
In `SSA.V4b3f8f5b.SC.Std`, **`satOrder_std_laws b`** proves law satisfaction
for either flag over any infinite name type with decidable equality. This
judgment interprets determinacy using a set of possible returns.

Given a law instance with valid typing premises, apply the theorem to
the instance and the run validity of **both** regions at the exit stoup.
The result is their `CEqRegRuns` equation. No model law remains to be
assumed at the standard heap.

## Using a derivation

Choose a rule set `R`. Supply `hDet hU hRoT` in that order, followed
by the derivation. Each hypothesis is conditional on the corresponding
rule being enabled at the flag.

| Rule | Required property |
| --- | --- |
| `det` | `EqSemRuns.DetSoundOrder (poolEqRuns 𝔸)` |
| `fixUnif` | Full `(poolEqRuns 𝔸).Unif` |
| `roInv` | `Ref.SafeRel.RoInvAtR (scTot (thr 𝔸)) .tot` |

* `CDerOn.soundOrder_std_laws` gives `Ref.CJudg.SemOrder`.
* `CEq.sound_std_order_laws` gives `HoldsRuns` for an equation.
* `CDerOn.reg_order_std_laws` gives run validity and the order effect
  for a partial region. Total typing retains its total safety clause.

The [hidden-thread example][effect] takes partial typings of a fork
with immediate join and of the corresponding inline sequence. The
effects can differ. `effR_forkJoin_of_der_runs` gives the fork the
**inline sequence's** order effect. The [client][client] combines this
with the fork's own validity. The [generic rule][genericEffect] works
directly on two valid regions and a proof of the inline effect.

## Where the laws come from

* [`Ref.poolForkLawsRuns hE hI hW1 hL hnb 𝓔`][fork] lifts the
  [thread scheduling laws](krishnaswami-fork-scheduling.md).
  It uses equivariance, no invention of names, W1, locality of
  every action and absence of blocked actions. Fork-first and
  fork-past retain their total typing premises. Fork-past obtains
  precision at a fitting start. With no fitting start, the two
  run comparisons follow directly from support.
* [`SSA.SC.AgreeAtRuns`][agree] decomposes the regions into supported
  prefixes and a common continuation. The prefixes must agree along
  frames when neither faults immediately on the owned world.
  [`AgreeAtRuns.poolEqAtRuns`][bridge] uses validity at a fitting
  start to exclude an immediate fault. It needs no safety assumption
  for the isolated prefixes. A fault (`none`) and a blocked step
  (`some ∅`) are distinct. The bridge still requires nonblocking.
  [`poolInnerLawsRuns_std`][inner] covers heap equations, flip,
  observation and discarding an unused observation.
* `poolRoLawsOrder_std` uses the [corrected tree laws](krishnaswami-pool-runs-law.md)
  and the total read-only return theorem. Discard relies on refinement
  to a return at a fitting start. A nondivergent first cut alone
  would be insufficient.

## Source and versions

[Neel Krishnaswami][notice] wrote the definitions and proofs in
*ssa-v2*, `lean/SSA/SC/{Conc,Std}`, at
`e04d168ec2635047a28e811ac3a9ae083c458cab`. The [file table][files]
records the eleven changes from `4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1`,
including Git blobs and SHA-256 digests. Silmaril adapted the imports,
names and proof layout and wrote the clients on 2026-12-17.

The [name table][names] identifies 43 additions and 14 new proofs of
earlier statements. The latter live under `SSA.Ve04d168e`. The new
order laws live under `SSA.V4b3f8f5b` with aliases in `SSA.Ref` and
`SSA.SC.Std`. The date of the proof and the version of the judgment
are distinct. Use the qualified `SSA.V4b3f8f5b.SC.EqSemRuns.SatOrder`
and `SSA.V4b3f8f5b.Ref.CJudg.ValidOrder` for these laws. The earlier
[single-witness judgment](standard-pool-assembly.md) has its own theorem,
`SSA.SC.Std.satOrder_std_single b`.

The immediate-fault predicate belongs to `SSA.Machine`. Threadwise
safety in the source uses the library spelling `SafeDRev`.
`SSA.SC.AgreeAtRuns` coexists with Silmaril's independent
`SSA.Designated.SC.AgreeAtRuns`. Use the fully qualified name when
both namespaces are open.

## Reproduce

The [audit][audit] checks owners, aliases, earlier signatures and
the effect judgment. The closure audit covers all 24 source topics
in the [umbrella][root], including the earlier Thread increments.

```sh
m=Silmaril.SSA.KrishnaswamiForkRuns.Thms
make check CHECK_TARGETS="+$m +Silmaril.SSA.RunCong.StandardLaws.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/fork-assembly/Client.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/fork-assembly/Audit.lean
lake env lean -DwarningAsError=true --run tests/ssa/krishnaswami/ClosureAudit.lean 24 KrishnaswamiForkRuns
lake env leanchecker --fresh "$m"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[root]: ../../../../Silmaril/SSA/KrishnaswamiForkRuns/Thms.lean
[laws]: ../../../../Silmaril/SSA/KrishnaswamiForkRuns/Std/SoundRunsOrderLaws/Thms.lean
[effect]: ../../../../Silmaril/SSA/KrishnaswamiForkRuns/Std/EffOrderForkRuns/Thms.lean
[genericEffect]: ../../../../Silmaril/SSA/KrishnaswamiForkRuns/Conc/EffOrderForkRuns/Thms.lean
[fork]: ../../../../Silmaril/SSA/KrishnaswamiForkRuns/Conc/EqPoolRunsFork/Thms.lean
[agree]: ../../../../Silmaril/SSA/KrishnaswamiForkRuns/Conc/LawAgree/Defs.lean
[bridge]: ../../../../Silmaril/SSA/KrishnaswamiForkRuns/Conc/EqPoolRunsLaw/Thms.lean
[inner]: ../../../../Silmaril/SSA/KrishnaswamiForkRuns/Std/AxAgreeRuns/Thms.lean
[files]: ../delta-fork-assembly.tsv
[names]: ../fork-assembly-names.tsv
[client]: ../../../../tests/ssa/fork-assembly/Client.lean
[audit]: ../../../../tests/ssa/fork-assembly/Audit.lean
