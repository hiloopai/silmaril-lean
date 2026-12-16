# Closed-program effects in Neel Krishnaswami’s concurrent SSA

[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md) designed the
calculus, models, specifications and scheduler and proved the foundational
results in *ssa-v2*. The source revision is
`80df7eaef18731316a51ccf036a32b6eb662b033`. The [port guide](ssa-krishnaswami.md)
and notice document authorship and third-party provenance. The T5 proofs
below are new Silmaril work. They resolve the three outcome claims of
`notes/concurrent/theorems.md` §6.3 for the pinned Lean calculus and qualify
the proposed argument in `notes/concurrent/proofs-laws.md`, T5.

## What an effect guarantees

Import [Silmaril.SSA.EffectResults.Thms](../../../Silmaril/SSA/EffectResults/Thms.lean).
Names below are in `SSA.EffectResults`. Apply `standard hd he hp hj` to a
closed, single-exit region in either typing mode. Here `hd` is its derivation
in the standard heap model, `he` says its effect has predicate `π`, `hp`
satisfies the precondition with owned heap `h`, empty thread and lock tokens
and `Obs.obs ⊤ ∅`, and `hj : Join h g w` supplies any compatible frame.

The conclusion is [`Result r w π`](../../../Silmaril/SSA/EffectResults/Defs.lean).
`outcomes r w` abbreviates the full ghost machine’s literal
`I.M.withSched.out (run (ClosedPoolSafety.closedPool r)) w`.

| Predicate | Scheduler outcome | Reachable pools |
| --- | --- | --- |
| `nb` | `some O` with `O.Nonempty` | Children and locks are allowed. |
| `det` | `some {o}` | No thread node, child or lock. |
| `ro` | `some {none}` or `some {some (Res.mk ∅ (x, w))}` | No thread node, child or lock. |

Outer `none` means some run faults. All three conclusions exclude it. Inner
`none` records divergence. Finite exits are compared in `Nom.Res`, which
binds the names made during a run. Blocking contributes no element. A
singleton therefore expresses uniqueness among the recorded results.
`NoThreads` checks every tree root in every state reached by finite
`PoolStep`s, including the initial state and nodes that cannot step.

## Hypotheses and source map

* `effect` consumes the original `CEffReg (EffSem.std …)`. It needs an
  equivariant base machine that invents no names, local actions, the
  separation algebra law W1, and a nonempty lock-formula type.
* `typed` adds W2 and valid operation specifications. It uses
  `Conc/EffStd` for `CDerOn` excluding the two equality-to-effect rules.
  `typed_of_eq` permits all rules of `CDer` with an equality satisfying
  the inner laws and preserving the effects. `standard` discharges these
  premises with `Std/EqTEq` and `Std/EqTEqEff`.
* `pool_nb` starts from `PiSafe` with the original `Thread/PsiNb` and
  empty stop postcondition. It excludes reachable pool faults and proves
  pool divergence or a finite pool exit. `Thread/World` tracks the
  whole heap, each thread’s part, handles and lock resources. The chosen
  schedule follows one possible ordinary segment in its current frame.
  Paused threads retain the stronger predicate quantified over all frames.
  At a thread operation the resource split is updated for both
  continuations. An auxiliary machine disables ordinary actions during
  this proof step. Every step it supplies is proved to be a step of the
  original pool. If there is no finite exit, these states witness
  `PoolDiverges` by coinduction.
* `pool_det` and `pool_ro` use `Thread/Gen`, `Thread/Ends`,
  `Thread/PsiDet`, `Thread/PsiRo` and `Thread/PsiAgree`. **The pin gives
  neither predicate to fork.** The only permitted thread node is
  `stop`, and the main thread’s stop postcondition is empty. Thus T5
  here requires no confluence theorem for interleaved deterministic
  children. The proof relates the annotated first segment to the erased
  pool in both directions, renaming fresh steps to avoid hidden names.
  Injecting exit values into the segment’s sum type reflects equality
  in `Nom.Res`.
* `Thread/Pool` and `Thread/PoolClosed2` relate runs, exits and divergence
  to the scheduler. `Conc/Closed` gives the inclusion of the restricted
  ghost machine in the full one. The two have identical outcomes on
  fault-free inputs, and the no-thread property survives this inclusion.

Source module names in this list are relative to `lean/SSA/`. The
[proof modules](../../../Silmaril/Proofs/SSA/EffectResults/) adapt parts of
Krishnaswami’s erasure, frame and pool arguments and Silmaril’s
[closed-pool safety](ssa-closed-pool-safety.md) proofs.

## Checked boundaries

* `conflict` applies all three effects to the existing typed program with
  competing inhales. From any heap it also reaches a stuck configuration.
  `conflict_changes_heap` shows a reachable heap different from the empty
  initial heap. Read-only describes the observable finite result.
* `choose_typed`, `choose_exits` and `choose_outcomes` give a typed
  nonblocking choice with two distinct exit tags, even after restriction.
* `detach_threads` proves that the existing typed program `forkDetach`
  has a nonempty result set and reaches a fork after allocation.

The last examples are in
[Silmaril.SSA.EffectResults.Examples.Thms](../../../Silmaril/SSA/EffectResults/Examples/Thms.lean).
No fairness assumption is made. The stronger all-runs nonblocking
interpretation and its limits under equality transfer are treated in
[closed-pool safety](ssa-closed-pool-safety.md). Theorems for other
thread generators, including one that assigns `det` to fork, would
require a separate argument.

## Build

```sh
lake build --wfail +Silmaril.SSA.EffectResults.Thms +Silmaril.SSA.EffectResults.Examples.Thms
```
