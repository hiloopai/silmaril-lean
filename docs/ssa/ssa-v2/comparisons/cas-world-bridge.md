# When does the step-one pool give a native RA world?

**From a valid framed start in the standard model, for closed resource-typed
programs at every reachable scheduler state.** The two invariants can use the same known
names, physical memory, views and environment. For an arbitrary snapshot
the implication fails. Enlarging the known names repairs two support
obligations. A detached child may still need a formula.

**Neel Krishnaswami** gives the hand argument in *ssa-v2*,
`notes/concurrent/ra/cas.md` §4.5, lines 546–559 at
[`e12336bd2bf1086fc0c25a4b0fdf748215ba19a5`][pin].
He proved the individual-thread correspondence (RA-C), both scheduler
invariants and the closed initialization `rSafeD_good`.
The [slot construction][defs], [theorems][api] and detached-child
counterexample here are Silmaril's additions. See the [original pin and
third-party credits][notice].

## A single configuration

Import `Silmaril.SSA.CASWorldBridge.Thms`. Names below are in
`SSA.CASWorldBridge`. Here `R : RAV.Over M B` relates a machine on RA
memories to its sequentially consistent (SC) machine. `World` abbreviates
Krishnaswami's `RAV.Good` with `Beside.refl R.MR`, `WExt.none`, lifted
formulas and lifted main postconditions.

Given `RInv` at `D`, take the tokens `τ` from `rel.whole`. Use
`decompose` to obtain the native parts `p`. Use `main_univ` for unrestricted
SC posts or supply `MainPost` for stronger ones. For **any** such
decomposition and `D ⊆ E`, `world_iff` proves that the reconstructed
world holds at `E` exactly when

1. `supp V ⊆ E` for the entire record of thread and lock views,
2. `supp (m, τ) ⊆ E` for the physical memory and all tokens,
3. `Detached sem f s σ` holds. If a scheduler child is absent from both
   the SC pool and the handle table, the fallback formula `f` must
   accept the empty part.

Take `E = D` for the fixed-name rule. `good` chooses
`D ∪ supp V ∪ supp (m, τ)`. `enlarge` keeps the old invariant there.
`not_faults` proves absence of reachable faults via native (RA-K)
from `RInv` and the detached condition alone.

### Why the premises matter

- [`WholeToken.unknown_view`][unknown] raises the main view at an
  unknown name, preserving currency and `RInv`. Every native world
  at the old names fails `Good.vD`. The [snapshot client][snapshot]
  checks the failure and rebuilds the world at larger names.
- `detached_counterexample` interprets every formula as the empty
  **set**. The SC pool has a returning main. The scheduler also records
  a detached child at `stop`. Both supports fit, yet **no** native
  world exists at any names, even with arbitrary parts, tokens and
  main posts. Native safety would put the child's part in an empty
  set. This is a snapshot of the abstract model, with no claim of
  reachability from a typed fork.

The iff concerns the indicated slot assignment. Other assignments might
give a departed child a nonempty part. The standard formula `emp`
accepts the empty part and discharges the condition uniformly.

### Where the resources go

| Native obligation | Construction |
| --- | --- |
| G1 and G5, thread trees and safety | Live threads keep their annotated trees. `CurAll.thr` and (RA-C) lift SC safety. A live child's run formula agrees with its handle when both exist. A departed joinable child takes its stopped table part at its own view by `CurAll.ent`. |
| G2, product and environment | `split_product` splits the **existing** memory by `Over.eraseP_split`. `Decomposition.frame_eq` identifies the specified frame by uniqueness of a subpart over its erasure. |
| G3 and G4, handles and locks | The table gives the handle and lock formulas. A free lock keeps its lifted invariant by `CurAll.lock`. A held lock keeps the unit. |
| G6, no action clause | `WExt.none.Inv` is true. Its slot retains the product of the remaining SC slots, including run tokens, outbox and rest. The slot need not equal `emp`. |
| G7, known names | Child ids come from `Corr`. The two support bounds above supply the other fields. |

If the main has left, its part in the outbox has no currency guarantee
from `CurAll`. The construction keeps that resource in the residual
and checks its main post at the unit. The run theorem keeps the main
in the pool and preserves the full return assertion.

## Actual executions

`Framed.reaches` starts at a pool with a live main, no run token for its
id, a fixed physical frame with empty tokens, and the SC return post.
It uses equivariance of the formula interpretation and return post and
a formula accepting `emp`. `closed` initializes those pool facts from
SC safety with an empty stop post and a view current on the owned part.
`typed_closed` derives safety and both equivariances from
`Designated.SC.CValidReg` in the empty context. The input must satisfy
the resource precondition beside the frame. The return post is
`Designated.Ref.postD` with the input obligation.

- [`Framed.freshen`][rename] moves hidden names out of the way when the
  scheduler reuses a name. The permutation fixes the scheduler, views,
  physical memory and frame. The logical main id can change.
- [`Framed.step`][step] reserves that id's run token in the logical
  environment for the application of `RInv.forward9BA`. Removing the
  reservation proves that the main still has no run token. This keeps
  its stop post empty through steps of **any** thread.
- [`Paired`][defs] gives both invariants at the literal endpoint of
  every finite `RPoolReaches`. `Paired.done` extracts a current main
  part satisfying the return post, separated from the original frame.

This is a prefix safety result for step one. It requires neither
termination nor fairness. It gives no atomic CAS clause, progress
guarantee, converse simulation or syntactic equality. The [lock client][lock]
uses Krishnaswami's partial derivation `dlProg_der` via `dlProg_valid`.
It constructs a three-step RA prefix with a held lock and a joinable
child, starting with any memory as frame and any initial view.

## Reproduce

```sh
set -e
api=Silmaril.SSA.CASWorldBridge.Thms
make check CHECK_TARGETS="+$api"
lake build --wfail "+$api" +Silmaril.SSA.WholeToken.Thms \
  +Silmaril.SSA.KrishnaswamiDesignations.Std.UnitDeadlock.Thms \
  +Silmaril.SSA.KrishnaswamiDesignations.RA.GhostBase.Thms
for f in tests/ssa/cas-world-bridge/*.lean
do
  lake env lean -DautoImplicit=false -DwarningAsError=true "$f"
done
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 CASWorldBridge
lake env leanchecker --fresh "$api"
```

### Source correspondence

The [note digest][manifest] is
`b2d807108a831af238121ef7756ae3749afab855369b5113f5d5109b811e1654`.
The public headers record the revisions of the reused Lean files.

| Krishnaswami's source under `lean/SSA/` | Public port |
| --- | --- |
| `RA/Inv.lean`, `RA/Cons.lean` | [`RInv`][inv], [(RA-C)][rac] at `418a92e2` |
| `RA/Forward.lean` | [`RInv.forward9BA`][forward] at `9ba67f0f` |
| `RA/Atomic/World.lean`, `RA/Atomic/WorldStep.lean` | [`Good`][world], [(RA-K)][rak] at `59941fd8` |
| `SC/Conc/Valid.lean`, `SC/Std/UnitDeadlock.lean` | [Resource validity][valid], [typed program][program] at `311db28d` |

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[pin]: ../krishnaswami-stage-ops.md
[manifest]: ../delta-stage-ops.tsv
[defs]: ../../../../Silmaril/SSA/CASWorldBridge/Defs.lean
[api]: ../../../../Silmaril/SSA/CASWorldBridge/Thms.lean
[unknown]: ../../../../Silmaril/SSA/WholeToken/Thms.lean
[rename]: ../../../../Silmaril/Proofs/SSA/CASWorldBridge/Rename.lean
[step]: ../../../../Silmaril/Proofs/SSA/CASWorldBridge/Step.lean
[lock]: ../../../../tests/ssa/cas-world-bridge/Lock.lean
[snapshot]: ../../../../tests/ssa/cas-world-bridge/Snapshot.lean
[inv]: ../../../../Silmaril/SSA/KrishnaswamiDec16/RA/Inv/Defs.lean
[rac]: ../../../../Silmaril/SSA/KrishnaswamiDec16/RA/Cons/Thms.lean
[forward]: ../../../../Silmaril/SSA/Krishnaswami9BA/RA/Forward/Thms.lean
[world]: ../../../../Silmaril/SSA/Krishnaswami599/RA/Atomic/World/Defs.lean
[rak]: ../../../../Silmaril/SSA/Krishnaswami599/RA/Atomic/WorldStep/Thms.lean
[valid]: ../../../../Silmaril/SSA/KrishnaswamiDesignations/Conc/Valid/Defs.lean
[program]: ../../../../Silmaril/SSA/KrishnaswamiDesignations/Std/UnitDeadlock/Thms.lean
