# Neel Krishnaswami’s SSA calculus at b387723

**Neel Krishnaswami** wrote the new laws and their proofs in *ssa-v2*,
`b38772309c535fd1b8fd0c80639f50b3617641aa`. Silmaril publishes this
adaptation with his permission. The [notice](../../NOTICES/KrishnaswamiSSA/README.md)
covers the original pin `80df7eaef18731316a51ccf036a32b6eb662b033`.
This extension uses the terms, rules and models of the
[418a92e calculus](ssa-krishnaswami-dec16.md). Both earlier imports stay valid.

## All fifteen thread and lock laws

At `418a92e`, the pool theorem for fork-first was available but
the term-level fields `forkFirst` and `forkPast` were still open.
Krishnaswami proved the fork-past pool theorem at `8acdeb8` and
both fields at `7887549`. The new proofs inhabit the **same**
`SSA.Ref.PoolThreadLawsD16` record. The result concerns L2 in
`notes/concurrent/theorems.md` and §4.12 of
`notes/concurrent/equations.md` for the later rules.

The paths below are relative to `lean/SSA/`. Names are in `SSA`.

| Topic | Public result and hypotheses |
| --- | --- |
| Thread/PoolShows | `Pool.ShLeB387 M sem E G s t` compares finite observations up to permutations fixing `G` and preserves infinite runs. Fixing `G` independently of either state allows transitivity without an inclusion of known-name sets. |
| Thread/PoolLawForkFirst, [PoolLawForkPast](../../Silmaril/SSA/KrishnaswamiB387/Thread/PoolLawForkPast/Thms.lean) | `Pool.EquivSRev.fork_past` moves a fork across the parent’s local prefix. The prefix must be total on the retained part of **every** admissible split. Both trees must be return-safe. Uses W1, equivariance of actions and formulas, persistence and no invention of names. |
| Conc/Local, [Thread/PoolLawGoals](../../Silmaril/SSA/KrishnaswamiB387/Thread/PoolLawGoals/Thms.lean) | `Ref.CTmD16.den_local_reg` supplies locality. `Ref.poolLaw_forkFirst` needs totality of the local child with a pure fact entailed by the precondition. `Ref.poolLaw_forkPast` needs totality of the local parent prefix on its own part. Both need validity of both sides. |
| [Std/EqPoolThr](../../Silmaril/SSA/KrishnaswamiB387/Std/EqPoolThr/Thms.lean) | `Ref.poolThreadLaws` assumes W1, machine equivariance, no invention and local actions. `Std.poolThreadLaws_std` supplies all four. `Std.sat_poolEq_proved` validates the laws. `Std.CEqD16.out_ctx_std` gives equal outcomes and excludes faults in typed contexts. |

### New Silmaril consequences

[Compatibility/Contexts](../../Silmaril/SSA/KrishnaswamiB387/Compatibility/Contexts/Thms.lean)
proves `Pool.ShLeB387.iff_shLe` at `G = s.1`.
`RAV.ctxEq_thr_std` combines the standard law record with the
release-acquire (RA) comparison of erased observations. Outer
`det` and `fixUnif` still need evidence when enabled. Disabling
just those two outer rules suffices for **either** flag. The
inner rules and outer thread and lock laws may all be enabled.

```lean
module
import Silmaril.SSA.KrishnaswamiB387.Compatibility.Contexts.Thms

open SSA

example : Ref.PoolThreadLawsD16 (Std.thrD16 ℤ) (Std.effSemD16 ℤ) (Std.effD16 ℤ) :=
  Std.poolThreadLaws_std

#check Pool.EquivSRev.fork_past
#check RAV.ctxEq_std_of_noDet_noFixUnif
```
