# Direct typing under decision 69

**Neel Krishnaswami** developed *ssa-v2*, its read-only rules and the
underlying safety and equality proofs. See the [notice and third-party
credits](../../../NOTICES/KrishnaswamiSSA/README.md). These new Silmaril
results admit both effect-equality typing rules in two settings.

| Desired conclusion | Operation specifications | Rule set and hypotheses |
| --- | --- | --- |
| Safety in the supplied relation | Any family | Disable `R false .roInv`. No SC machine, effect semantics or laws for the input axioms are needed. |
| SC safety and segment effects | Lift of valid ordinary specifications | All guarded rules are available under the model laws and inner effect transfer below. |

## Which premise changed?

The [guarded calculus](krishnaswami-stage-ops.md) at
`e12336bd2bf1086fc0c25a4b0fdf748215ba19a5` implements
[decision 69](comparisons/partial-locksets.md). In
`SSA.Lockset.Ref.CDer.roInv`, the added assertion must satisfy
`μ = .part → F'.LocksetFree`. In partial mode resetting the token's
lockset must preserve `F'` at every environment. The frame and exit
assertions may inspect the lockset. Total mode has no such premise.

The [StageClauses release](krishnaswami-stage-clauses.md) at
`ba3d87698082dbf9c06f1f019977db8371870361` supplies Krishnaswami's
[`scRuns_roInvAt`](../../../Silmaril/SSA/KrishnaswamiStageClauses/Conc/EffSafe/Thms.lean).
It uses W1, locality and segment effects to discharge the read-only
safety premise. Its [run typing corollaries](../../../Silmaril/SSA/KrishnaswamiStageClauses/Conc/SoundRuns/Thms.lean)
still exclude both effect-equality rules. Read-only behaviour defined by
run order alone leaves the exit lockset undetermined. The typing results
here use segment effects and retain the actual guard.

## When is transfer needed?

In the [generic safety proof](../../../Silmaril/SSA/LocksetRuns/Safety/Thms.lean),
`safeIn_step` uses Krishnaswami's B5a step for ordinary rules. Region
effect equality keeps the left term and its assertions. Label effect
equality also keeps the left term, and equality of the entry types
after erasing effects gives equality of their assertions.
`safeIn_of_no_roInv` thus needs only the one exclusion in the table.
Its conclusion on an equation is `True`. Its guarantee for a typing,
including a total typing, is exactly that of the supplied relation.

The [SC typing results](../../../Silmaril/SSA/LocksetRuns/Typing/Thms.lean)
assume equivariance, no invention of names, W1 for support of joins,
local actions and ordinary specifications valid with their freshness
conditions.

* `typing_iff` adds the effect generator laws and, when the read-only
  rule is enabled, `RoInvAt Es μ` in each mode. It passes the guard to
  that law and transports the other steps to the [lifted calculus](specified-runs.md).
* `runs_iff` discharges the read-only laws for partial runs and SC
  total safety. Soundness of all typings **including effects** is then
  equivalent to [inner transfer](../../../Silmaril/SSA/SpecifiedRuns/Typing/Defs.lean)
  for enabled rules on premises derivable in the **guarded** calculus.
  The right typing's effect must transfer to the left. Necessity follows
  by applying the two typing rules. No conversion from arbitrary run
  validity to tree safety is assumed.
* `typing_std` uses [`CDerOn.toSpecified`](../../../Silmaril/SSA/KrishnaswamiStageOps/Compatibility/Thms.lean)
  and the standard lifted theorem. Action effects must be valid. Input
  axioms on SC-valid terms must entail equality at the type. These
  hypotheses suffice for every rule set. No effect transfer from
  observational equality or effect soundness for arbitrary unlifted
  specifications follows.

## Public client and checks

```lean
module

import Silmaril.SSA.LocksetRuns.Thms

#check SSA.LocksetRuns.safeIn_of_no_roInv
#check SSA.LocksetRuns.runs_iff
#check SSA.LocksetRuns.typing_std
```

The [client](../../../tests/ssa/lockset-runs/Client.lean) changes label
effects at an arbitrary family, combines region effect equality with
the partial guard, applies the total rule to arbitrary assertions and
recovers the transfer criterion from standard typing soundness.

```sh
lake build --wfail +Silmaril.SSA.LocksetRuns.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/lockset-runs/Client.lean
lake env lean -DwarningAsError=true tests/ssa/lockset-runs/Audit.lean
lake env leanchecker --fresh Silmaril.SSA.LocksetRuns.Thms
make check CHECK_TARGETS=+Silmaril.SSA.LocksetRuns.Thms
node tests/ssa/krishnaswami/check_docs.cjs
```
