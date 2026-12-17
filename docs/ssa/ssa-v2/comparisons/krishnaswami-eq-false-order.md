# Inner SC equations supply the comparisons for effect transfer

**[Neel Krishnaswami][credit]** proves the two comparisons needed at
the original `eqEffectReg` and `eqEffectLab` rules in *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 and
`lean/SSA/SC/Conc/EqFalseOrder.lean`. In each case the receiver is
below the donor in the SC pool order on runs. This is the direction
needed to inherit an effect.

| [Author theorem][author] in `SSA.Ref.CDerOn` | Where it gives `Pool.LeRet` |
| --- | --- |
| `leRet_eqReg_false` | Every part of the region's precondition, with the environment and part known |
| `leRet_eqLab_false` | Every admitted part at every label entry, also with the incoming value known |

The principal has an empty stop post. Both proofs start from derivability
with flag `false`. They use [soundness at a type][stage] with threadwise
safety, then the embedding of equality at a type in pool equality on
runs. No conversion from run validity to threadwise safety is needed.

## Choose the hypotheses

The original statements require equivariance, no invention, W1,
locality of actions, I0 (no empty success set), valid specifications
and action effects, and sound primitive axioms at a type. For enabled
outer rules they also ask for satisfaction of the laws, deterministic
choice soundness and unrestricted uniformity.

Silmaril's [two corollaries][root] use Krishnaswami's
[`eq_sound_poolR_inner`][inner] directly. They drop the three outer
hypotheses, even if those rules are enabled. The flag must still be
`false`. These statements supply `hEqR` and `hEqL` of
`CDerOn.effR` in `SC/Conc/SoundOrder`. They do not discharge its
determinacy hypotheses for sequencing and feedback or its exclusion
of `roInv`. For all flags in the fixed heap calculus, see
[standard run-effect soundness](run-effect-sound.md).

## Import and check

The [client][client] derives the first projection of a pair of stoups
and applies the equation to unit. Both author results apply on every
owned part whose names are known.

```lean
module
import Silmaril.SSA.KrishnaswamiEqFalseOrder.Thms

#check SSA.Ref.CDerOn.leRet_eqReg_false
#check SSA.Ref.CDerOn.leRet_eqLab_false
#check SSA.RunOrder.Ref.CDerOn.leRet_eqReg_inner
#check SSA.RunOrder.Ref.CDerOn.leRet_eqLab_inner
```

```sh
lake build --wfail +Silmaril.SSA.KrishnaswamiEqFalseOrder.Thms \
  +Silmaril.SSA.KrishnaswamiRunOrder.Std.EqTEq.Thms +Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms
lake env lean -DwarningAsError=true tests/ssa/krishnaswami/EqFalseOrder.lean
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiEqFalseOrder.Thms
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 1 KrishnaswamiEqFalseOrder
```

The audit covers four theorems in two modules. This additive port of
17 December 2026 keeps both original proofs. The [published rule
set][rules] calls the source's `EqSem.pool` and `Sat` by the names
`poolR` and `SatRun`, and similarly uses `sem_poolR` and
`holds_poolR_of_teq`. It retains `BaseDes` and `CRuleD16`.

| Source | Git object |
| --- | --- |
| Revision | `6b3366834d34a53b474adca390c61f152ba427fc` |
| `lean/` tree | `00d5cebc601bb6e9f2eff82d91323d60b3ff6c8f` |
| `EqFalseOrder.lean` blob | `adf807b17f3bbccc2b9063c3d618bffcd81c07ed` |

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[author]: ../../../../Silmaril/SSA/KrishnaswamiEqFalseOrder/Conc/EqFalseOrder/Thms.lean
[root]: ../../../../Silmaril/SSA/KrishnaswamiEqFalseOrder/Thms.lean
[stage]: ../../../../Silmaril/SSA/KrishnaswamiRunOrder/Conc/EqPoolHolesR/Thms.lean
[inner]: ../../../../Silmaril/SSA/KrishnaswamiRunOrder/Conc/EqTEqPoolR/Thms.lean
[client]: ../../../../tests/ssa/krishnaswami/EqFalseOrder.lean
[rules]: ../krishnaswami-run-order.md
