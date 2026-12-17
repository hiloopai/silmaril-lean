# Transferring effects along inner SC equations

**[Neel Krishnaswami][credit]** proves L22 in *ssa-v2*,
`notes/concurrent/invariant-safety.md` §7.10 and
`lean/SSA/SC/{Conc,Std}/SoundOrderEq.lean` at
`3e0e589565ee1810ba65365ae8e9dcc325f5510f`.
A region or label can inherit a promise from an equal term, in either
partial or total mode. The receiving term must already be typed in
that mode. The donor needs only a partial typing.

For the revised rule table at `2cf150ea`, see
[concurrent SC proofs with partial read-only framing](krishnaswami-lift-conc.md).

## Why the direction matters

At flag `false`, [inner equality][inner] puts the **receiver below the
donor** in the pool order `LeRet` at each admitted part and known-name
set. For labels it does so at every admitted input value. The
[proof][proof] takes this direction from the two-way comparison and
supplies it to the [effect induction][effects]. The flag belongs to
the equation used in the transfer. There is no need to disable outer
rules or assume their soundness. Both `TySafeIn` and `EffR` reduce
to `True` on equation judgments, so L22 itself proves no new equality.
To rename an instantiated `LeRet` comparison, [permute the reservation,
both trees and the owned part together](comparisons/krishnaswami-perm-runs.md).

## Select a theorem

| Header and source names | Premises and conclusion |
| --- | --- |
| [`SSA.Ref.CDerOn.effR_eq`, `reg_effR_eq`, `lab_effR_eq`][conc] | Typing safety on runs and run effects, or just the region or label effect. Require the model laws below and typed equality for each primitive axiom whose two region triples are valid. |
| [`SSA.SC.Std.CDerOn.effR_eq_std`, `reg_effR_eq_std`, `lab_effR_eq_std`][std] | For the fixed heap axioms, `teqAt_ax` supplies typed equality. The author retains `DetSeq`, `DetLoop` and the exclusion of `roInv` at both flags. |
| [`effR_part_std`, `effR_agree_std`][std] | For a partial region and arbitrary axioms, the earlier segment proof needs both inner equation-to-effect rules disabled. On the common domain with the fixed axioms the two effect proofs agree by proof irrelevance. The effect is available there even without supplying the two determinacy proofs. |

The general theorem assumes machine equivariance and locality, no
invention of names, W1 for joins, valid specifications and action
effects, I0 (no empty success set), deterministic sequencing and
feedback, and exclusion of `roInv` at both flags. It uses the
original derivation system. For derivations checked directly on
valid runs, see [soundness on runs](comparisons/krishnaswami-sound-runs.md).

For the heap, import `Silmaril.SSA.RunEffects.DetLoop.Thms` alongside
`Silmaril.SSA.KrishnaswamiSoundOrderEq.Thms`. Given the rule exclusion
`hRo` and derivation `h`, use

```lean
SSA.SC.Std.CDerOn.effR_eq_std
  SSA.RunEffects.DetSeq.standard SSA.RunEffects.DetLoop.standard hRo h
```

These independent [sequencing](deterministic-sequencing.md) and
[feedback](deterministic-loops.md) proofs leave only the rule
exclusion for the fixed axioms. The author’s signatures are unchanged.

## Reproduce

Silmaril adapted the eight author theorems on 17 December 2026.
The generic and heap constants live in `SSA.RunOrder.Ref.CDerOn`
and `SSA.Designated.SC.Std.CDerOn`. The earlier run comparison is
named `eq_sound_poolR_inner` in this library. The [client][client]
checks the eight original spellings and their owners. It erases the
promises on the first projection of a pair, then restores them by
`eqEffectLab` and, after application to unit, by `eqEffectReg`.

```sh
m=Silmaril.SSA.KrishnaswamiSoundOrderEq.Thms
make check CHECK_TARGETS="+$m +Silmaril.SSA.RunEffects.DetLoop.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/SoundOrderEq.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 2 KrishnaswamiSoundOrderEq
lake env leanchecker --fresh "$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[credit]: ../../../NOTICES/KrishnaswamiSSA/README.md
[inner]: comparisons/krishnaswami-eq-false-order.md
[proof]: ../../../Silmaril/Proofs/SSA/KrishnaswamiSoundOrderEq/Conc/SoundOrderEq.lean
[effects]: comparisons/krishnaswami-effect-gen.md#from-a-pool-promise-to-a-typing
[conc]: ../../../Silmaril/SSA/KrishnaswamiSoundOrderEq/Conc/SoundOrderEq/Thms.lean
[std]: ../../../Silmaril/SSA/KrishnaswamiSoundOrderEq/Std/SoundOrderEq/Thms.lean
[client]: ../../../tests/ssa/krishnaswami/SoundOrderEq.lean
