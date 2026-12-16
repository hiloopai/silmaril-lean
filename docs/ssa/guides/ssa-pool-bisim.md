# From Neel Krishnaswami’s first segments to open pools

**Neel Krishnaswami** designed the concurrent model and wrote the original
Lean development and notes in *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[attribution and permission notice](../../../NOTICES/KrishnaswamiSSA/README.md)
and [guide to the pinned library and its sources](ssa-krishnaswami.md).
This extension proves **P7 and its ordered form (P8) on unbounded trees**.
It derives **G6** for Krishnaswami’s semantic programs with holes,
including scheduler divergence. It also gives two maps
from Krishnaswami’s **G4** resumptions to open-pool behavior, one at a
fixed type and one on all trees of a locally enabled machine.

Import [`Silmaril.SSA.PoolBisim.Thms`](../../../Silmaril/SSA/PoolBisim/Thms.lean)
for the results and [`Defs`](../../../Silmaril/SSA/PoolBisim/Defs.lean) for
the observations, types and equivalences. All names below start with `SSA.`.

## Which theorem applies?

| Premise | Theorem | Conclusion |
| --- | --- | --- |
| Typed first-segment refinement `TRef` | `Machine.TRef.leS`, `Machine.TRef.showsInf` | Full `Pool.LeS`, including both infinite-run clauses |
| Typed first-segment equality `TEq` | `Machine.TEq.equivS`, `Machine.TEq.showsInf` | Full `Pool.EquivS`, including both infinite-run clauses |
| `Bisim` and both trees safe at the given type | `Machine.Bisim.equivS` | Full `Pool.EquivS` |
| `Bisim`, common support and `PoolBisim.LocalEnabled M` | `Machine.Bisim.showsLeS` | Inclusion of all observations, also in reverse by symmetry |
| Concurrent model with local actions and name laws | `Ref.poolBridgeT` | The original `Ref.PoolBridgeT` predicate, with `Ref.PoolBridgeT.inf` for infinite runs |

The first four rows use `NomSepAlg.W1` (support of a join is the union),
`Machine.PersAct` for each action, machine equivariance, `Machine.NoInvent`
and equivariance of formula interpretation. The typed pool bridges work without
monotone postconditions, a bound on thread depth, finite branching or
a global precision hypothesis on formulas. In particular,
`Machine.Bisim.equivS` goes directly to pools. It does not strengthen
Krishnaswami’s `Machine.Bisim.tEq` about **all** splits allowed by a type.

The observations are the pinned predicates in
[`Thread.PoolEnv`](../../../Silmaril/SSA/Krishnaswami/Thread/PoolEnv/Defs.lean).

| Query | What a run witnesses |
| --- | --- |
| `ends τ r` | It reaches exactly the configuration `τ` with no live thread and environment state `r`. |
| `covers r` | It reaches `r`. |
| `divAt r` | It reaches `r` and can then diverge using only pool steps, including by reaching a thread at bottom. |
| `infs` | It has infinitely many marked environment moves. |

`PoolBisim.observations_subset_iff` identifies set inclusion with `Pool.PoolLe`.
For two known configurations with the same table, parts, tokens, outbox
and rest, `PoolBisim.observations_all_tRef` gives **inclusion** of observation
sets. It takes a good source pool and a forward simulation at each changed
thread’s part and stop postcondition. The following theorems give **equality**.

- `PoolBisim.observations_all_tEq` takes a good source pool and typed
  equality at each changed thread’s part and stop postcondition.
- `PoolBisim.observations_all_safe` takes two good pools and pointwise bisimulation.
- `PoolBisim.observations_all` takes a fitting source pool, pointwise
  bisimulation and local enabling.

The initial thread domain is finite by the definition of a pool. There is
no bound on how many children a run can create.

## Ordered P7 at a thread node

Krishnaswami leaves the order on trees with thread nodes open in P8.
The new relation `M.TRef sem Q Sp D c d p` takes the direction
**every observation of `c` is possible for `d`**. Its unfolding
`Machine.TRefF` keeps the known part, both safety premises and the
original `EndRel` and `NodeRel`. It uses the forward half of segment
agreement, [`Machine.RelHalf`](../../../Silmaril/SSA/Krishnaswami/Par/RelNom/Defs.lean).
For a matched exit the environment ends in the same state and allocates
the same names. The thread ends with the same world part. Names made
only on the right can avoid any prescribed finite set. At a thread
action, matching continues at every result and resource split in
`Gives`, with the child’s own postconditions at a fork.

| Task | API in `SSA.Machine` |
| --- | --- |
| Build or use the greatest simulation | `TRef.unfold`, `TRef.fold`, `TRef.coind`, `TEq.tRef` |
| Change known names or postconditions | `TRef.weaken`, `TRef.smul` |
| Compare safe machine trees | `TRef.thrF_iff` identifies the order with `RefNom` on supported inputs |
| Compare a common thread action | `TRef.thr_iff` tests continuations at every larger set of known names. `TRef.thr'` needs only the initial set for monotone postconditions. |
| Compose comparisons | `TRef.refl`, `TRef.trans` at a fixed type. `TRef.trans'` also permits different intermediate names and postconditions. |

The **preorder laws** use the same precision and monotonicity hypotheses
as Krishnaswami’s `TEq.refl` and `TEq.trans`. A safe release needs only
one split, whereas `NodeRel` quantifies over all splits. In composition,
freshly renaming names private to the middle tree allows both simulations
to use the split of the outer trees. The **pool bridge** itself uses
neither global lock precision nor postcondition monotonicity.

`PoolBisim.strict_fork` lifts Krishnaswami’s token example through a
fresh fork. Both parents return. One child keeps the token and diverges.
The other gives it up before diverging, so the environment can take it.
The theorem proves forward `TRef` and `Pool.Le`, and refutes reverse
`TRef`. It makes no claim about reverse `Pool.Le`. In general the
bridge gives a sufficient condition for pool inclusion. It does not
identify mutual simulations with `TEq`.

## Contexts and divergence

In `SSA.Pool`, `Fill.TRef` and `Fill.TEq` compare supported fillings at
each hole argument and each part of its precondition. The return
postcondition is the hole’s declared one. The empty stop postcondition
prevents a filling from stopping its thread. `Fill.TRef.has` derives the
typing of both fillings from their pointwise simulations.

- `Holed.le_of_tRef` and `Holed.equiv_of_tEq` give the full open-pool
  comparison after substitution, for any stop postcondition of the context.
- `Fill.TRef.ctxLe` and `Fill.TEq.ctxEq` give the closed scheduler
  comparison in every `Holed` program with empty stop postcondition.
  The initial part has no tokens, the frame fits and its names are
  known. Krishnaswami’s adequacy theorem requires a nonempty formula type.
- `Fill.CtxLe.diverges` and `Fill.CtxEq.diverges_iff` transport
  `M.withSched.Diverges` itself. A fault would mask all outcomes.
  Once typing rules out faults, `none_mem_out_iff` identifies the
  **inner** `none` in the outcome set with a possible divergent run.

This covers unbounded iteration in the pinned `Holed` grammar. The
result concerns possible divergence and has no fairness premise.
Showing which syntactic contexts admit a `Holed` derivation is a separate
obligation. No claim about arbitrary functions of fillings is needed.

## Two interpretations of a resumption

Krishnaswami’s `Machine.toRes` maps a finitely supported tree to its
bisimulation class in the complete Elgot monad `Machine.res`. The following
names are in `SSA.PoolBisim`.

**At a type**, fix the known names, part, return postcondition and stop
postcondition. `SafeRes` is the subtype of the original resumptions with
at least one representative safe there. `safeResToPool` maps this subtype
onto the quotient of `SafeTree` by `Pool.EquivS`.
`safeResToPool_toSafeRes`, `safeResToPool_surjective` and
`safeResToPool_eq_iff` prove the computation rule, surjectivity and exact
equality criterion. With unrestricted returns, `safeResObservations_toRes`
computes all four observations at a fitting start whose stop token admits
the stop postcondition. Safety of one representative is not asserted to
imply safety of all representatives.

**On all finitely supported trees**, `LocalEnabled` says that a successful
action on a whole, preserving the frame and allocating away from the
action’s support, does not fault on the acting thread’s part alone.
`localEnabled_of_noFault` gives one sufficient condition. This is an
extra requirement for the untyped result. `PersAct` guarantees replay
in a different frame only after nonfaulting on the part has been established.
An unsafe thread can otherwise depend on a frame supplied by another
thread. A possible fault does not erase a `DivAt` witness in this semantics.
The [counterexample for unsafe trees](ssa-pool-bisim-counter.md) proves
this failure. Its theorem
[`Silmaril.SSA.PoolBisimCounter.no_divAt_on_res`](../../../Silmaril/SSA/PoolBisimCounter/Thms.lean)
rules out even a single divergence test on the quotient in general.
Its child can take a step on a positive whole while faulting on its own
empty part, violating `LocalEnabled`.

Under this condition, `resToPool` maps every resumption onto a `PoolClass`.
Two classes are equal exactly when the four open-pool tests agree in
both directions at every part, beginning at **any** common support
(`toPool_eq_iff`). The empty stop postcondition in `ShowsLe` allows every
optional token for these tests. The equation

```text
resToPool (toRes m) = toPool m
```

determines the map uniquely (`resToPool_toRes`, `resToPool_unique`,
`resToPool_surjective`). At a particular start, `resObservations_toRes`
gives the observations of any representative supported by the known
names. Both concrete evaluators use a union over eligible representatives.
It is empty if there are none. The class map itself needs no choice of
initial names.

The `_ret`, `_bind` and `_dagger` theorems for `resToPool` and
`resObservations` compute return, sequencing and iteration using admissible
tree lifts. They do not give a complete Elgot monad on pool classes or
independent operations on raw observation sets. They do not assert
coalgebraic finality, fairness or detection of deadlock.

## Why the unbounded proof works

Krishnaswami proved the finite clauses on arbitrary trees and all four
clauses at bounded thread depth. Truncation introduces bottom at a cut.
Divergences of successively deeper truncations need not fit together.

The [new proof](../../../Silmaril/Proofs/SSA/PoolBisim/) uses runs that may
temporarily edit continuations just before a thread action.

1. `Pair`, `Project` and `Embed` treat the remaining pool as a named
   environment for the focused first segment. An edit of a replacement
   back to the original continuation lets the auxiliary run reuse its
   old suffix. Removing the edit uses only a forward match from the
   original to the replacement. `Stay` handles runs where
   the focus never takes its next thread action. `Match` reconnects the
   other runs to their original suffix. `Local`, `Perm` and `Match`
   separate names made by the focus from those of the passive pool,
   reserve the names required for the next action and rename fresh
   allocations while fixing the original known names.
2. `Strip` replaces each edited action by a genuine step followed by
   substitutions, including both continuations of a fork. For the direct
   safe proof, a fitting pool’s table supplies lock precision at the
   moment of the action. `safe_gives` (in the proof file
   `Precision.lean`) and `Pair.lean` adapt Krishnaswami’s
   `Machine.SafeDF.gives` and `Machine.Bisim.tEq` to this local argument.
3. `Input` assigns a finite budget to the thread actions before the
   next mark or halt. In `Extract`, removing an edit that requires a
   new prefix strictly decreases that budget. Without an edit the
   prefix gets shorter. Each mark allows a new budget. After a halt,
   each turn gives a genuine step or the run reaches bottom. These
   two progress arguments justify coinduction without compactness.
   `Normalize` combines them with the finite clauses. `All` applies
   single-thread replacement across the initial pool.

## Source correspondence and checks

References below are relative to Krishnaswami’s pinned *ssa-v2*.
The [original Lean headers](../../../Silmaril/SSA/Krishnaswami/) remain separate.

| Source | Role |
| --- | --- |
| `notes/concurrent/model.md` §§5.9–5.12, `theorems.md` G4, G6, P6–P8 | The equalities, pool observations and the unbounded and ordered claims |
| `notes/concurrent/proofs-pools.md` P7–P8, `proofs-monad.md` G4 and G6 | Segment replacement, quotient interpretation and equality by programs with holes |
| `lean/SSA/Thread/{PoolBridgeFin,PoolForget,TEqRefl}.lean` | Earlier bridge, forgetting names and the precision argument |
| `lean/SSA/Thread/{TEq,TEqLaws,TEqSmul,TEqTrans}.lean` | Krishnaswami’s coinduction, node, permutation and composition proofs adapted to forward matching in `Defs`, `Refine` and `Trans` |
| `lean/SSA/Par/{RelNom,RelNomSmul}.lean`, `lean/SSA/Thread/DetCounterDiv.lean` | Original segment simulation and token example. `Inversion` and the strict fork comparison are new. |
| `lean/SSA/Thread/{PoolHoles,PoolHolesAdequacy,PoolAdequacy}.lean` | Original typed substitution and scheduler adequacy used for G6 |
| `lean/SSA/Seg/Res.lean`, `lean/SSA/Conc/EqPoolBridgeFin.lean` | Original resumption monad and concurrent bridge predicate |

The Git tree of `notes/concurrent/` is `453f92403bc3f1de55df6dc5fac2be2c390e7d80`.
The SHA-256 of `lean/SSA/Thread/TEqRefl.lean` is
`4aa482f466e9b21761676dfe19c63d64171d716d76c422d6778a3ab10f93fe50`.
Krishnaswami’s [third-party references](ssa-krishnaswami.md#sources-cited-by-the-development)
give the background on local actions and resumptions.

With the [repository prerequisites](../../development.md), run from a checkout
of Silmaril. No additional source download is needed.

```sh
lake build --wfail +Silmaril.SSA.PoolBisim.Thms
make check CHECK_TARGETS=+Silmaril.SSA.PoolBisim.Thms
lake env leanchecker --fresh Silmaril.SSA.PoolBisim.Thms
```

To inspect the main statements and their transitive axioms in Lean, use

```lean
module
import Silmaril.SSA.PoolBisim.Thms

#check @SSA.Machine.TEq.equivS
#check @SSA.Machine.Bisim.equivS
#check @SSA.Machine.TRef.thr_iff
#print axioms SSA.Machine.TRef.leS
#print axioms SSA.PoolBisim.observations_all_tRef
#print axioms SSA.PoolBisim.strict_fork
#print axioms SSA.Pool.Fill.TRef.ctxLe
#print axioms SSA.Pool.Fill.TEq.ctxEq
#print axioms SSA.Pool.Fill.CtxEq.diverges_iff
#print axioms SSA.Ref.poolBridgeT
#print axioms SSA.PoolBisim.safeResToPool_eq_iff
#print axioms SSA.PoolBisim.observations_all
#print axioms SSA.PoolBisim.resToPool_toRes
```
