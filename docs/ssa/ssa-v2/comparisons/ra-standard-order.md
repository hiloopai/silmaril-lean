# Which SC equations hold in RA programs typed on runs?

**Every derived equation of the standard heap calculus holds at either flag.**
Closing programs may invoke the region or label, fork, join and loop.
At each admissible start, neither release–acquire (RA) scheduler can
fault. Both have the same possible deadlocks, divergence and nominal
exits after erasing memory histories.

[**Neel Krishnaswami**][credit] defines the machines, calculus and single-witness
effects in *ssa-v2*. See `lean/SSA/RA/SafetyInstOrder.lean` and
`lean/SSA/SC/Conc/SoundRunsOrder.lean` at
`91606423ed9193770e48350c67aa21fd6071f21c`, and
`notes/concurrent/refinement.md` §4.15, rows 6–7, at
`26b65f27bbb41acd9277548fd81c824699bcaaa2`.
The proofs here are independent Silmaril contributions. They use
[his soundness theorems](krishnaswami-sound-runs.md), the
[standard SC interpretation](standard-semorder.md) and
[closed RA adequacy](closed-over-plus.md).
For the inductive version and a repair of the invariant rule,
see [native RA typing with inductive determinacy](ra-inductive-order.md).

## From a typing or equation

| API in `SSA.RAStandardOrder` | Guarantee |
| --- | --- |
| [`native_iff`, `rsafe`, `standard`, `standard_all`][judg] | The standard specifications, effect algebra and heap axioms give the author's `SemInOrder` and `RSafe` for every derivation, including total typings and both endpoints of equations. |
| [`regionEq`, `labelEq`][api] | Either flag of a standard equation gives RA contextual equality. Each label call supplies its own input. |
| [`regionEq_at_iff`][ctx] | Given a pool equation, restrict its input by entailment and choose any output contract. Under I0, RA contextual equality at the new contract is equivalent to partial SC run validity of one side there. |
| [`not_roInvAtR`][judg] | On the standard heap with natural-number names, the universal native read-only invariant premise fails in **both** modes. |

At a typing, `SemInOrder` adds native RA safety to `SemOrder`. At an
equation the two have identical meaning. **Endpoint safety is a separate
result.** The standard derivation also has threadwise SC safety by
`RunOrder.SC.Std.sound_runs`. Krishnaswami's RA-C equivalence gives
`RSafe`, preserving the mode and the total obligation test. This route
allows every rule, including `roInv`. It does not extend the rules to
arbitrary semantic premises. Effects and open equations are interpreted
on SC runs.

## Exactly which contexts?

The [RA tests][defs] use the same fillings, specifications and
`HoledRuns` programs as [SC contextual order](run-contexts.md).
The main starts with empty tokens and cannot stop without returning.
Its view must be current on the owned part (`CurAt`). The idle frame
may have arbitrary histories.

* [`holed`][ctx] derives run validity by substitution and rules out
  reachable RA faults. `CtxLe.test` compares two nonfaulting sets.
  `CtxEq.closed` evaluates equality in one closing program.
* `ctxLe_iff` and `ctxEq_iff` preserve and reflect SC contextual
  comparisons for any non-atomic `Over` with equivariant satisfaction.
  Erase each RA input for preservation. Lift the entire SC world,
  including the frame, for reflection.
* `ctxLe` derives this inclusion from pointwise pool order and both
  run typings. Here I0 excludes an empty success set for a base
  action. The standard heap satisfies I0. The two reflection
  equivalences do not need it.

These tests compare **erased** closed observations. They do not compare
raw histories, impose fairness, characterize open pool order by closing
tests, or cover atomic actions.

## A fork with a stronger postcondition

Krishnaswami's [G1](total-invariant-on-runs.md) transfers a zero cell
to a child. Its declared contract permits any occupied cell back.
The child makes no write. The [client][client] proves the following.

* At the wide contract the fork/join has a native total typing.
  It is contextually equal to two serial returns.
* At the exact zero-cell contract all run-typed RA tests still agree.
  The earlier threadwise RA relation fails because the join must also
  accept a cell containing one.
* In every compatible history with a current owned view the only
  erased outcome is unit with the original whole heap. The client
  also constructs an initial memory and view by lifting the cell.

The [refutation][proof] transfers G1 through RA-C in each mode. No
reachable RA race or fault is needed to refute the universal premise.

```lean
module
import Silmaril.SSA.RAStandardOrder.Thms

open SSA SSA.Designated.Ref SSA.RunEffects.TotalInvariant

example : RAStandardOrder.CtxEq (RAV.overT ℕ) T.sem (regTy post pre) ∅
    (regFill parallel) (regFill serial) :=
  RAStandardOrder.regionEq (RAV.overT ℕ) equation
```

```sh
m=Silmaril.SSA.RAStandardOrder.Thms
make check CHECK_TARGETS="+$m +Silmaril.SSA.Refinement.ClosedOverPlus.Context.Defs +Silmaril.SSA.RunCong.Closed.Examples.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/ra-standard-order/Client.lean
lake env leanchecker --fresh "$m"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 RAStandardOrder
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[judg]: ../../../../Silmaril/SSA/RAStandardOrder/Judgment/Thms.lean
[proof]: ../../../../Silmaril/Proofs/SSA/RAStandardOrder/Judgment.lean
[defs]: ../../../../Silmaril/SSA/RAStandardOrder/Context/Defs.lean
[ctx]: ../../../../Silmaril/SSA/RAStandardOrder/Context/Thms.lean
[api]: ../../../../Silmaril/SSA/RAStandardOrder/Thms.lean
[client]: ../../../../tests/ssa/ra-standard-order/Client.lean
