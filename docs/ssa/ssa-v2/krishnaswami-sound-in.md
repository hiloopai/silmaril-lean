# Which total relation does soundness use?

[**Neel Krishnaswami**][notice] proved the generic induction and its
three applications in *ssa-v2*, revision
`8360033b656a3b51a45fcdc93550dac5f49a034f`. The change lets a proof
use the safety relation of its own total mode. It leaves the meaning
of the SC and RA soundness conclusions unchanged.

The [source index](delta-sound-in.tsv) covers the complete change
from `d15f413c1839f5a8b212e7e273a8cf17f6c6e4cc`.
The Git trees at this revision are
`1eec88b9b1ce25f7357a9ebb5ee7c45b36d1b725` for `lean/` and
`685efb303ff0edffa64e2c7d9edf3f70da024fb1` for `notes/`.
See `notes/concurrent/invariant-safety.md` §7.12, “The total mode
in the induction”, and `notes/concurrent/total-runs.md` §10.7.

Import [`Silmaril.SSA.KrishnaswamiSoundIn.Thms`][root]. The
[name index](sound-in-names.tsv) maps the 16 additions, one revised
statement and three revised proofs to `SSA.V8360033b`. Silmaril
split the headers from the proofs, qualified the names and supplied
the clients below. All four earlier theorems remain available in
`SSA.Va743ddf4.Ref.CDerOn`. The derivations still use that version
of the calculus, including decision 72(b) on the equation flag.
The three affected source modules are identical at `a743ddf4`
and the parent of this revision.

## What changes in the induction?

[`Ref.CDerOn.soundIn`][sc] takes a moded safety relation 𝒮, a family
of equalities on runs `E b`, and a derivation of `j` using rules
`R b`. It concludes `j.SemIn 𝒮 E`. A typing has safety in its own
mode and its effect on the run order. An equation holds in `E b`.
Neither this interpretation nor the ordinary `j.Sem E` changes.

Let `Rt = (𝒮.rel .tot).toSafeRel`. The [new definitions][defs]
and [comparison theorems][mode] address three uses of a total premise.

| Where it is used | What the proof needs |
| --- | --- |
| Validity on runs | `Ref.Safety.Moded.ToRunsPart` maps `SafeIn 𝒮` to `SafeT Rt`. This is the identity for total typings. To get run validity, first forget totality **inside 𝒮**, then use the partial case. Both sides of equations also use partial validity. |
| `law` | `SC.EqSemRuns.SatOrderIn` reads the law's typing premises as `ValidT Rt`, which pairs `SafeT Rt` with the unchanged effect. `Ref.CJudg.SemIn.validT` supplies these premises. Both sides of the law must be valid on runs. |
| `det` | `SC.EqSemRuns.DetSoundOrderIn` takes a partial left side and a total right side in `Rt`. Both carry nonblocking effects, the right also carries determinism, and the ghost choice must equal the right side. The conclusion equates the two sides. |

At `scTot`, the four comparison equivalences recover `Safe`,
`Valid`, `SatOrder` and `DetSoundOrder`. The two `.anti` theorems
transport law and determinism soundness to smaller sets of admissible
premises. They give no converse transport to a larger total relation.

The remaining assumptions are unchanged. The machine is equivariant,
invents no names, has local actions and never returns `some ∅` for
an action. The world satisfies W1. Specifications are valid with
their freshness flags, and action effects are valid. At **each**
flag the selected rules require the corresponding law, order
inclusion for either effect-transfer rule, determinism, unrestricted
or measured uniformity, and read-only invariance in the partial mode.
Order inclusion is at the flag of the premise equation even when the
conclusion is a typing.

## Which applications are proved?

All three callers use their existing `ToRuns` proof through
`toRunsPart`, `satOrderIn` and `detSoundOrderIn`. Their types
are unchanged.

| Theorem in `Ref.CDerOn` | Interpretation |
| --- | --- |
| [`sound`][sc] | Sequentially consistent (SC) run safety and ordinary total safety, with partial read-only invariance supplied by `scRuns_roInvAtR`. |
| [`sound_ra_byThread`][thread] | Release/acquire (RA) safety via `raSafety`. The selection must exclude `roInv` at both flags. |
| [`sound_ra`][ra] | `raRunsSafety` through erasure. `raRuns_roInvAtR` supplies partial read-only invariance. |

For RA, an `Over` instance supplies the SC machine and world laws.
Equations and effects still have their SC run interpretation.

## What remains of (P6) at this pin?

The source already has `scRunsTotClSafety` in
`lean/SSA/SC/Conc/TotClSafety.lean`. Its partial relation is
`scRuns`, so `ToRunsPart` follows by cases. The standard typing
corollaries in `SC/Std/TotCl.lean` enter hereditary total safety
(T⇓) **after** ordinary soundness. Section 7.12 instead proposes
using T⇓ throughout the induction. For the pool interpretation with
the relevant rules enabled, the next step is to prove
`DetSoundOrderIn` and `SatOrderIn` at `scTotCl`.

- For `det`, the existing `Pool.DetConv` asks for nondivergence
  beside arbitrary environments and tables. In
  `SC/Thread/PoolTotClDiv.lean`, `TotCl.not_divAt` requires a
  permutation action on the environment states, a start with a
  superset of the known names, a fitting pool and a
  compatible stop postcondition, as well as W1, persistent actions,
  equivariance of machine and formula interpretation, and no invention.
  Section 7.12 proposes restricting the converse to such starts
  (`DetConvStart`). Look at `hndc` in `DetThru.conv`
  (`SC/Thread/DetThruOrder.lean`). The call to `hnd` there already
  has a start and fit. In `SC/Conc/DetOrder.lean`,
  `pool_detSoundOrder` picks an allowed level and lockset with
  `exists_allows`. At that pair `scTotCl` has an empty stop
  postcondition. This pin does not implement the revised converse.
- For `discard`, `TotCl.ends_of_ro` gives a return above the tree
  in the run order given a start, read-only effect, the model
  assumptions and an empty stop postcondition.
- For `fork-first` and `fork-past`, the existing proofs use an
  ordinary `SafeDTot True` witness at each part satisfying the local
  region's precondition, existentially choosing level, postconditions
  and lockset. A local tree can be below a witness with threads.
  Krishnaswami names the missing implication `TotClLocalEnds`.

Thus this revision proves step (1) of §7.12. It does not discharge
the hereditary law and determinism premises or establish all of (P6).

Krishnaswami takes the next step at
`aa55df56b101537cecd84b3411535fad12ca07fb`, outside this port.
See `lean/SSA/SC/Conc/TotClSound.lean` and
`lean/SSA/SC/Std/TotCl.lean` at that revision.
`detSoundOrderIn_totCl_std` supplies determinism.
`satOrderIn_totCl_std` assumes `TotClLocalEnds`, and
`CDerOn.sound_std_totCl` also assumes uniformity wherever
`fixUnif` is enabled.

## Reproduce the checks

The [independent client][client] projects a paired continuation and
jumps to it. It derives a ghost choice equation using the flip law,
applies `det`, and transfers the strong effect to a total typing at
either premise flag. The precondition holds everywhere. It applies
all three callers on the standard heap, excluding only `fixUnif`
and `roInv`. In a separate derivation, `chosenTotal` applies
`soundIn` directly to the jump with **any** moded safety whose
partial relation is `scRuns`. It uses `partialRuns` and keeps
`roInv` enabled, excluding `law`, `det` and `fixUnif`.
`hereditaryJump` instantiates it at `scRunsTotClSafety`, using
T⇓ throughout that derivation.
The [audit][audit] checks public owners, old and new types, direct
proof dependencies and transitive axioms.

```sh
m=Silmaril.SSA.KrishnaswamiSoundIn.Thms
s=Silmaril.SSA.KrishnaswamiStep2.Std
le=Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.Le.Thms
cl=Silmaril.SSA.KrishnaswamiHereditaryLaws.Conc.TotClSafety.Thms
make check CHECK_TARGETS="+$m +$s.SoundRunsOrderLaws.Thms +$s.Le.Thms +$le +$cl"
lake env lean -DwarningAsError=true tests/ssa/krishnaswami/SoundIn.lean
lake env lean -DwarningAsError=true --run tests/ssa/krishnaswami/SoundInAudit.lean
lake env leanchecker --fresh "$m"
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[root]: ../../../Silmaril/SSA/KrishnaswamiSoundIn/Thms.lean
[sc]: ../../../Silmaril/SSA/KrishnaswamiSoundIn/SC/Conc/SoundRunsOrder/Thms.lean
[defs]: ../../../Silmaril/SSA/KrishnaswamiSoundIn/SC/Conc/TotalMode/Defs.lean
[mode]: ../../../Silmaril/SSA/KrishnaswamiSoundIn/SC/Conc/TotalMode/Thms.lean
[thread]: ../../../Silmaril/SSA/KrishnaswamiSoundIn/RA/SafetyInstOrder/Thms.lean
[ra]: ../../../Silmaril/SSA/KrishnaswamiSoundIn/RA/SafetyRunsErase/Thms.lean
[client]: ../../../tests/ssa/krishnaswami/SoundIn.lean
[audit]: ../../../tests/ssa/krishnaswami/SoundInAudit.lean
