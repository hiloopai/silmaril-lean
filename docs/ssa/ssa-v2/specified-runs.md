# Direct SC typing for lifted operation specifications

**Neel Krishnaswami** wrote *ssa-v2*, its operation rules, SC semantics
and inner equality proofs. See the [credits](../../../NOTICES/KrishnaswamiSSA/README.md)
and the [OpSpecs release](krishnaswami-op-specs.md) at
`db2bf41d12833a510b8ee1587ae99ffde24d850b`.
This Silmaril extension transports the [designated typing proof](designated-runs.md)
to `SSA.Specified.Ref.CDerOn` over the lift of an ordinary specification.

## Which rules are covered?

All of them for the standard segment effects, subject to the hypotheses
below. `SSA.SpecifiedRuns.typing_std` gives partial run validity or SC
total safety according to the mode, together with the semantic effect.
Forgetting total safety also gives run validity. The
[original run theorem](../../../Silmaril/SSA/KrishnaswamiOpSpecs/Conc/SoundRuns/Thms.lean)
asks for `ToSC` when effect equality is enabled. The new typing result
needs no conversion from arbitrary run triples to tree safety.

```lean
module

import Silmaril.SSA.SpecifiedRuns.Thms

#check SSA.DesignatedRuns.scRuns_roInv
#check SSA.SpecifiedRuns.runs_iff
#check SSA.SpecifiedRuns.typing_std
```

The [strict client](../../../tests/ssa/specified-runs/Client.lean) combines
inner effect equality with partial `roInv`, changes a label's entry
effects, and derives run validity for a fresh operation in total mode.
Its continuation uses an arbitrary rest `G` entailed by `F.wk`.

## Hypotheses and proof

* [`runs_iff`](../../../Silmaril/SSA/SpecifiedRuns/Typing/Thms.lean)
  assumes machine equivariance, no invention of names, W1 (support
  of a join is the union of supports), local actions, valid ordinary
  specifications with their freshness conditions and the generator
  laws for the effect semantics. For any rule set `R`, soundness of
  all its typings, **including their effects**, is equivalent to
  [`Transfer`](../../../Silmaril/SSA/SpecifiedRuns/Typing/Defs.lean) at
  enabled inner equation rules with derivable premises. Necessity
  applies the two actual typing constructors. The characterization
  makes no necessity claim for safety alone.
* `typing_iff` works with any moded safety relation for the lift.
  It asks for segment invariance in both modes when `R false .roInv`
  holds. The [bridge](../../../Silmaril/SSA/SpecifiedRuns/Lift/Thms.lean)
  uses Krishnaswami's `opXAt_lift_iff` to keep the same relations.
  `step_of_lift` transports premises interpreted by
  [`TyMeaning`](../../../Silmaril/SSA/DesignatedRuns/Transfer/Defs.lean).
  Krishnaswami's `lift_post_entails` and its fresh version let an
  operation use its original frame for both safety and effect. This
  works even when `R` excludes syntactic consequence. Equations
  carry no induction claim. Their derivations supply the witnesses
  for effect transfer.
* `typing_std` assumes valid action effects and that each input axiom
  on two SC-valid terms entails equality at the type. Krishnaswami's
  [inner equality theorem](../../../Silmaril/SSA/KrishnaswamiOpSpecs/Conc/EqTEqSound/Thms.lean)
  and preservation of effects discharge transfer. The generator laws
  follow for the standard effects.

## Read-only invariance and decision 69

The run relation and segment clause are shared with the designated
calculus. Given W1, run validity, `CEffReg Es L r P δ` and `δ.ro`,
`SSA.DesignatedRuns.scRuns_roInv` applies unchanged. Each exit
assertion holds at the entry token, even if it reads the lockset.

[Decision 69](comparisons/partial-locksets.md) chooses lockset
independence of the **added assertion** for the partial rule based on
run order. A comparison below a return or bottom alone leaves the exit
lockset undetermined. At `db2bf41d` the constructor still accepts
arbitrary added assertions. At `e12336bd` Krishnaswami adds
`μ = .part → F'.LocksetFree` and provides `SafeRel.RoInv.toAt` to
specialize segment invariance to the mode. Total mode is unchanged.
The theorems above use the `db2bf41d` constructors and segment effects.
They do not establish an order-based effect semantics, effect transfer
from observational equality, or SC soundness for unlifted exchanges.

For the revised constructors, see [direct typing under decision 69](lockset-runs.md).
The effect transfer test there ranges only over derivations that obey
the partial-mode guard.

## Reproduce

```sh
lake build --wfail +Silmaril.SSA.SpecifiedRuns.Thms +Silmaril.SSA.DesignatedRuns.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/specified-runs/Client.lean
lake env lean -DwarningAsError=true tests/ssa/specified-runs/Audit.lean
lake env lean -DwarningAsError=true tests/ssa/designated-runs/Audit.lean
lake env leanchecker --fresh Silmaril.SSA.SpecifiedRuns.Thms
make check CHECK_TARGETS="+Silmaril.SSA.SpecifiedRuns.Thms +Silmaril.SSA.DesignatedRuns.Thms"
node tests/ssa/krishnaswami/check_docs.cjs
```
