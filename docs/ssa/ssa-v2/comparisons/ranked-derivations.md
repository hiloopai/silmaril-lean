# Outer uniformity from the SC equation rules

**Every derivable square in Neel Krishnaswami’s revised standard-heap
calculus gives equal loops on runs.** This includes premises that
themselves use outer uniformity. A pure map may forget names that
live children still know. There is no variant, fairness or uniform
bound on loop length. Binary choice is available.

Krishnaswami’s [*ssa-v2*][notice], `notes/concurrent/equations.md`
§4.6, `refinement.md` §4.14 and `ghost.md` on `fix-unif`, supplies
the [rules and SC model][run] at
`aec6fb553e800aebde68380dab7b86ef6da49fba`. The [later pool
names][orders] refer to the same run order. Silmaril adds the
interpretation by ordinal tests and the proofs below. It reuses
Krishnaswami’s soundness induction, pool simulations, law
factorizations and five-observation results. Adaptations are credited
in the proof modules.

## The precise implication

The source body `t` can exit at `K` or repeat at `M`. The target
`t'` can exit at `K` or repeat at `M'`. The square compares running
`t` and mapping its repeat output by `h` with mapping the input by
`h` and running `t'`. Both loops use the same exit `s`. The
[four partial typings and square][api] use the standard lifted
specifications, effects and fixed axioms. Purity of `h` is required.
The only assumptions on the atom type are decidable equality and
infinitude.

| Entry point in [`SSA.RunOrder.SC.Std`][api] | Guarantee |
| --- | --- |
| `fixUnif_runs` | Both directions of run refinement between `fix s t` and `h.ssubst (fix s t')`, from unrestricted `CDer` premises. |
| `transfer_ranked` | At every fitting typed start and fixed named schedule, a source delay budget implies a target budget. Each bounds the wait for successive marks independently of how many are requested. The two budgets can differ. |
| `noRankDrop_of_derivation` | Discharges the [ordinal test][rank] for any derived outer label equation, in particular the premise before closing the loop. |
| `sound_runs`, `sound_derivation`, `CEq.holds_runs` | T2 for any rule selector, including all rules at both flags. Typing judgments retain their semantics. |
| `CEq.ctxEqR_runs` | T3 in typed SC pool contexts for region equations at either flag. |

The observations are termination, coverage of observer states,
autonomous divergence at a specified observer endpoint, a run with
infinitely many marked observer moves, and possible joint stuckness.
The last test is required in **both** directions. The law table has
fourteen thread laws and excludes exchanging two acquisitions.

## Why the proof transfers infinite runs

1. [Refine equality][model] by also comparing well-founded tests.
   One test requests a reachable marked move followed by a smaller
   test. A family requests every member at the same state. Passing
   *all* tests yields one infinitely marked run. Passing every finite
   mark count alone does not. The [delay theorem][delay] then gives
   the budget for each prescribed schedule.
2. [Composition][open] carries the stop post of each child and tests
   all larger known sets. A continuation can be compared before
   forgetting its private names. At feedback, unroll to a real mark
   and induct on the remaining test. The [reverse proof][back] keeps
   the original input available while resuming on its projection.
   [Run uniformity][loops] also transfers the endpoint divergence and
   stuckness tests.
3. For a fixed local actor, [choose one successor][max] meeting
   every test that any successor meets. Accessible states are ordered
   by ordinal rank and infinitely marked states pass all tests.
   There are finitely many internal outcomes up to permutations
   fixing the current known names. The observer may branch infinitely.
   For permutations moving known names, see [renaming the open
   order together with its observer](run-equivariance.md).
   This maximum lets a total local prefix [move ahead of the
   observer][advance] even for a family of tests.
4. [Thread rules][threads] use this argument for fork-first and
   fork-past under their original totality premises. [Heap and
   choice rules][heap] compare returning prefixes before a common
   continuation. [Read-only rules][read] also handle divergence.
   [Determinacy][det] uses the original effects and a [single
   autonomous completion][replay] that can replay observer moves.
5. [Induct on the original derivation][induction] with equality at
   a type for inner rules and the refined equality for outer rules.
   Project back to the run order. The rank comparison is a
   **consequence** of derivability.

The stronger *semantic* statement `(poolEq A).Unif` asks about
arbitrary tree squares known only to be equal on runs. That
statement remains open here. The semantic theorem `ranked_unif`
uses the finer relation. There is no claim about other axiom tables,
RA uniformity, or an effective procedure for computing a budget.

## Check the public API

Save the Lean block as `Client.lean` in a temporary directory and
set `d` to its absolute path. Run from the repository root.
Krishnaswami’s [N1 lock example][n1] shows why the stuckness test
matters even when all the revised syntactic rules are available.

```sh
p=Silmaril.SSA.Refinement.UniformSwap.RankDerivation.Thms
n=Silmaril.SSA.KrishnaswamiRunOrder.Std.Stuck.Thms
make check CHECK_TARGETS="+$p +$n"
lake env lean -R "$d" -DautoImplicit=false -DwarningAsError=true -o "$d/Client.olean" "$d/Client.lean"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" leanchecker --fresh Client' sh "$d"
```

```lean
module
import Silmaril.SSA.Refinement.UniformSwap.RankDerivation.Thms
import Silmaril.SSA.KrishnaswamiRunOrder.Std.Stuck.Thms

namespace SSA.RunOrder.SC.Std

open Designated.SC Designated.Ref Designated.Ref.RunUniformity
open Designated.SC.Std (specs eff ax n1L n1R n1Ty n1Pre)
open scoped ProdAlg

example : Sound ℕ (fun _ _ => True) := sound_runs

example {R : Bool → SSA.Ref.CRuleD16 → Prop} (x : OuterSquare ℕ R) :
    CEqLab (poolEq ℕ) x.L (.fix x.s x.t) (x.h.ssubst (.fix x.s x.t')) x.M ∧
      Transfers x.M (.fix x.s x.t) (x.h.ssubst (.fix x.s x.t')) :=
  ⟨fixUnif_runs x.pure x.ds.toCDer x.dt.toCDer x.dt'.toCDer x.dh.toCDer x.premise.toCDer,
   transfer_ranked x⟩

example {R : Bool → SSA.Ref.CRuleD16 → Prop} (x : OuterSquare ℕ R) :
    ¬ UniformSwap.BodyGap x.M x.t x.t' x.h :=
  (UniformSwap.noRankDrop_iff x.pure).mp (noRankDrop_of_derivation x.premise)

-- N1. An observer holding the lock can block the left branch.
example : ¬ RunOrder.Ref.CDer (specs ℕ).lift (eff ℕ) (ax ℕ)
    (.eqReg true n1Ty (CTm.choice n1L n1R) n1R n1Pre) :=
  fun d => n1_not_leR (sound_derivation d)

#print axioms sound_runs
#print axioms fixUnif_runs
#print axioms transfer_ranked

end SSA.RunOrder.SC.Std
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[run]: ../krishnaswami-run-order.md
[orders]: ../krishnaswami-pool-orders.md
[api]: ../../../../Silmaril/SSA/Refinement/UniformSwap/RankDerivation/Thms.lean
[rank]: rank-uniformity.md
[delay]: run-uniformity.md
[model]: ../../../../Silmaril/SSA/Refinement/UniformSwap/RankRuns/Defs.lean
[open]: ../../../../Silmaril/SSA/Refinement/UniformSwap/RankOpen/Thms.lean
[back]: ../../../../Silmaril/Proofs/SSA/Refinement/UniformSwap/RankReverse.lean
[loops]: ../../../../Silmaril/Proofs/SSA/Refinement/UniformSwap/RankRuns.lean
[max]: ../../../../Silmaril/Proofs/SSA/Refinement/UniformSwap/RankMaximum.lean
[advance]: ../../../../Silmaril/Proofs/SSA/Refinement/UniformSwap/RankAdvance.lean
[threads]: ../../../../Silmaril/Proofs/SSA/Refinement/UniformSwap/RankThreads.lean
[heap]: ../../../../Silmaril/Proofs/SSA/Refinement/UniformSwap/RankHeap.lean
[read]: ../../../../Silmaril/Proofs/SSA/Refinement/UniformSwap/RankInner.lean
[det]: ../../../../Silmaril/Proofs/SSA/Refinement/UniformSwap/RankDet.lean
[replay]: ../../../../Silmaril/SSA/Refinement/DeterministicPools/Replay/Thms.lean
[induction]: ../../../../Silmaril/Proofs/SSA/Refinement/UniformSwap/RankDerivation.lean
[n1]: ../../../../Silmaril/SSA/KrishnaswamiRunOrder/Std/Stuck/Thms.lean
