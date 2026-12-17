# Total scheduler triples and finite work on SC runs

[**Neel Krishnaswami**][notice], *ssa-v2*,
`notes/concurrent/total-runs.md` §§1.4, 3.4 and 9,
revision `2a6dc9b04c26ee5d743c6330178da0673a4bf605`.

**For a closed program, total correctness of the scheduler passes
down return refinement (P1). For a thread with a proof of total
safety, every run has finite internal work (P2).** P2 applies to the
thread with the proof. P1 does not transfer P2 to the lower thread
beside an arbitrary observer.

Import [`Silmaril.SSA.KrishnaswamiTotalRuns.Thms`][api] for the five
new author modules and two Silmaril comparisons. The
[earlier independent proofs](comparisons/total-runs.md) remain in
`Silmaril.SSA.TotalRuns.Thms`.

For a witness that can vary with each initial state, see Krishnaswami’s
[pointwise total-closure laws and scheduler theorem](krishnaswami-total-routine.md).

## P1 · Which program needs a total typing?

Take two closed regions at the same entry. Derive their equation
at either flag and a total typing of the **right** region. Its
return post is `obs(⊤, ∅) ∗ Q`. Start the **left** region in a
world admitted at that obligation with empty tokens. Under every
compatible frame its scheduler cannot fault, diverge or block. Each
nominal exit meets `Machine.plus (exitPostT Q)` with the frame
preserved. The equation can use a different exit assertion and grade.
This supplies no total typing of the left region.

| Evidence | Theorem |
| --- | --- |
| One upper tree, an order proof at each admitted owned world and a total scheduler triple upstairs | [`SSA.SC.Pool.LeRet.tripleTotal_closed_runs`][trees]. Give equivariance, no invention, W1, support of the world in the chosen reservation and I0. |
| The upper tree is totally safe at each such world | `LeRet.run_tripleTotal_below`. The return post has finite support and the principal stop post is empty. The safety and comparison reservations may differ. |
| A closed region valid in total mode and a forward comparison | [`SSA.SC.CValidRegT.run_tripleTotal_below`][regions]. For pool equality use `SSA.SC.PoolEqAtRuns.run_tripleTotal`. For typed semantic equality use `SSA.SC.CEqRegRuns.run_tripleTotal` with locality of the actions. |
| Two standard derivations under one rule set | [`SSA.SC.Std.CDerOn.run_tripleTotal_below_std`][std]. Supply full uniformity and total read-only invariance where their rules are enabled. `run_tripleTotal_below_std_noRo` excludes both rules at both flags. |
| Two standard derivations under arbitrary rule sets | Silmaril’s [`SSA.TotalRuns.standard_below`][strong] applies Krishnaswami’s closed-region theorem using [soundness for derived judgments](comparisons/standard-closed-runs.md). The equation and typing may even enable different rules. |

I0 says every **defined** base action has a response. It lets the
proof detect scheduler blocking in the pool order. In the earlier
`TotalRuns.closed_of_witnesses`, the upper tree may vary by owned
world and the scheduler-transfer step needs neither W1 nor a support
bound on the comparison reservation. The version starting from
threadwise safety uses W1 for the upper scheduler.

The [client][client] proves a total triple for allocation, read and
free with result 7 by typing only the direct exit in total mode.
`reduced_rules` uses the author's theorem.
`different_rules` uses Silmaril's corollary with the earlier
equation, whose rule set permits read-only invariance.

For the [Decision 76 version of the standard scheduler theorem](krishnaswami-total-mode-sc.md),
use `SSA.TotalMode.SC.run_tripleTotal_below_std`. Its proof transports
hereditary total validity across the equation.

## P2 · What counts as an infinite run?

In [`SSA.Sys.StepsInf`][sys], a finite prefix can contain both
internal steps and observer moves. It leads to bottom or to an
internal step after which the test holds again. Silmaril proves the
[exact comparison][compare] for every system and initial state.

```lean
module
import Silmaril.SSA.KrishnaswamiTotalRuns.Compatibility.Steps.Thms

open SSA

example {Y : Type*} (S : Sys Y) (s : Y) :
    S.StepsInf s ↔ (∃ t, S.Reach s t ∧ S.bot t) ∨ TotalRuns.InfSteps S s :=
  TotalRuns.stepsInf_iff S s
```

`TotalRuns.finiteSteps_iff` identifies the negation with the earlier
`FiniteSteps`. In the client, a state already at bottom passes
`StepsInf` with **no** transitions. An
[observer spinning beside return](../../../tests/ssa/total-runs/Client.lean)
has infinitely many marks and still satisfies `FiniteSteps`.

Krishnaswami’s `Sys.not_stepsInf` uses a well-founded rank.
An internal step strictly decreases it. A move can take zero or
more decreases. For [`SSA.SC.Pool.GoodTot.not_stepsInf`][pool]
the rank is the multiset of live thread stages.
`SSA.Machine.SafeDTot.not_stepsInf` starts with one totally safe
thread and any larger reservation. It needs no locality, I0, fitting
start or fairness premise. The number of steps can depend on the run.

## Scope and checks

The [source index](delta-total-runs.tsv) records every changed path
since `8d7296f6`. The generic and SC roots add imports. The public
umbrella collects this increment, leaving the earlier roots intact.
The source `SSA.SC.Pool` names are also available under `SSA.Pool`.
`Machine.SafeDTot.not_stepsInf` uses `SafeDTotRev`, the public
identity of Krishnaswami’s revised total safety relation.

Comparison on 17 December 2026 matched all 16 public types and both
definition values after translation of dependency names. The check
retains universes, binder kinds and bound-variable indices. It does
not compare theorem bodies. The public proofs are checked separately.

This source revision adds no total typing rule. It leaves the
witness proposals P3–P4, O1–O2 and validity beside native RA
observers undecided. See [current coverage](current.md#total-triples-on-runs)
for subsequent results.
Krishnaswami’s [two total closures](krishnaswami-total-closures.md)
address sequencing, variant loops and read-only strengthening.

```sh
m=Silmaril.SSA.KrishnaswamiTotalRuns.Thms
e=Silmaril.SSA.KrishnaswamiSharedRuns.Std.EqExample.Thms
make check CHECK_TARGETS="+$m +$e"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/TotalRuns.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 5 KrishnaswamiTotalRuns
lake env leanchecker --fresh "$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/KrishnaswamiTotalRuns/Thms.lean
[trees]: ../../../Silmaril/SSA/KrishnaswamiTotalRuns/Thread/PoolAdequacyTot/Thms.lean
[regions]: ../../../Silmaril/SSA/KrishnaswamiTotalRuns/Conc/ClosedBelow/Thms.lean
[std]: ../../../Silmaril/SSA/KrishnaswamiTotalRuns/Std/ClosedBelow/Thms.lean
[strong]: ../../../Silmaril/SSA/KrishnaswamiTotalRuns/Compatibility/Standard/Thms.lean
[client]: ../../../tests/ssa/krishnaswami/TotalRuns.lean
[sys]: ../../../Silmaril/SSA/KrishnaswamiTotalRuns/Run/SysSteps/Defs.lean
[compare]: ../../../Silmaril/SSA/KrishnaswamiTotalRuns/Compatibility/Steps/Thms.lean
[pool]: ../../../Silmaril/SSA/KrishnaswamiTotalRuns/Thread/PoolTotFin/Thms.lean
