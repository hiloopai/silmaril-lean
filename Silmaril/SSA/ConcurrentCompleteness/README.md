# Can closed scheduler observations recover the open pool?

**No.** In Neel Krishnaswami’s standard model, a region can allocate a lock
with invariant `emp` at level 0 or 1 and return that lock. The two regions
have the same closed scheduler outcomes in every permitted context. The open
pools differ even when the environment makes no moves. The theorem
[`not_complete`](Thms.lean) negates the converse of
[`SSA.Ref.PoolEqAt.ctxEq`](../Krishnaswami/Conc/EqPoolHoles/Thms.lean)
with the original observer and both validity premises, already for closed
standard-model regions.

Krishnaswami wrote *ssa-v2*, including the calculus, scheduler, standard model,
pool order and adequacy theorem P6. See the
[public notice](../../../NOTICES/KrishnaswamiSSA/README.md) for attribution,
third-party provenance and revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
The counterexample, strictness proof and erasure results here are new.
They answer the first question of `notes/concurrent/theorems.md` §6.4 for
the observations of `notes/concurrent/model.md` §§5.5–5.6, 5.10 and 5.12.

## Two observations of the same allocation

Both closed regions start with `obs(⊤, ∅)` on the empty part. The outcome
set of each contains the exit `νℓ. (ℓ, emp)`. The shared label allows the
whole unheld lock at either level,
together with the original obligation token. The two invariant formulas have
the same meaning `{emp}`. Their level is part of the formula stored by the
pool. The proof works for any two natural-number levels and any infinite atom
type with decidable equality.

* The closed observer computes `M.withSched.out (run (St.init (Tree.forget c))) w`.
  Erasure replaces the new-lock argument by unit. It commutes with sequencing
  and least iteration. With explicit hole nodes or syntactic contexts, the
  *entire erased trees* agree, including branches of a fork and infinite
  paths. A separate proof below gives equality of `out` for the original
  inductive programs. The comparison includes divergence and the fault
  alternative. The scheduler has no separate deadlock outcome.
* The open observer compares ends, finite coverage, divergence at an
  environment state, and infinitely many marked moves. An end includes the
  final table, outbox and rest. Start with empty tables, a known thread id and
  the stationary environment on the empty part. Choose ℓ outside the known
  names. In two steps the thread installs `(R, free emp)` at ℓ and returns.
  Inverting all terminating runs of the other allocation shows that matching
  this end requires the same formula `R`. Choosing another fresh name cannot
  change its level.

## Public interface

The namespace is `SSA.ConcurrentCompleteness`.

| Declaration | Statement |
| --- | --- |
| `ctxEq`, `counterexample`, `not_complete` | Agreement in the original `Pool.Fill.CtxEq` for all levels, the witness 0 versus 1, and the negation of the universal converse |
| `fill_equiv_iff_poolEqAt` | For any two valid regions, open equivalence of their singleton fillings is exactly the region comparison. The obligation token adds no atom to the support. |
| `TreeCtxEq`, `treeCtxEq_of_equiv` | §5.12 closed equality for [certified recursive tree contexts](../../../docs/ssa/guides/ssa-pool-contexts.md), and P6 under its original machine and formula hypotheses |
| `forget_plug`, `treeCtxEq_of_forget` | Equal erasures at every hole input give equal erasures at every address. The tree identity itself requires no safety or support hypothesis. |
| `forget_context`, `out_context` | The same identity through the calculus’s `CCtx.plug`, hence agreement for every environment and heap, even before restricting to typed region contexts |
| `pre_inhabited`, `typed`, `valid` | Concrete initial part, derivations in either mode with the empty extra equation set and no effect conversion, and both semantic validity premises |
| `allocation_ends`, `end_formula`, `formula_of_showsLe` | A precise invariant containing the empty part can be read from an open end. One direction of the open order suffices. |
| `allocation_exits`, `region_returns` | The stationary run yields a closed scheduler exit. For each standard region the outcome set includes the fresh lock and the empty heap. |
| `treeCtxEq`, `poolEqAt_iff`, `tree_counterexample` | Closed agreement for all levels, open agreement exactly at equal levels, and the instance 0 versus 1 |

The recursive context is an arbitrary graph of return, bottom, action and hole
nodes. Its address may recur in a child. `TreeCtxEq` quantifies over the
typing invariant and the context’s own support, a token-free initial part,
a frame and their product. The proof of closed agreement also covers graphs
without a typing certificate. No open-environment test is among the premises
of the closed observer.

## The original inductive programs

The pinned [`Pool.Holed`](../Krishnaswami/Thread/PoolHoles/Defs.lean)
judgement takes a function of the filling. For example, after a bind it
checks the continuation only at exits in the specified postcondition.
An unconstrained branch of that function could inspect the filling. Simply
asserting equality of the entire erased trees at every such branch would
leave a gap.

The [substitution proof](Holed/Thms.lean) uses a common intermediate filling.

1. Replace the allocation annotation by `a ↦ − ∗ a ↦ −`. Its meaning is empty
   because the two heap domains overlap. For each desired level, define an
   equivariant map that changes only unsatisfiable new-lock formulas to
   `emp` at that level. It sends the intermediate allocation to the
   corresponding original allocation. Erasure ignores either map.
2. A safe allocation has a witness for its invariant.
   `mapLocks_of_safe` uses this fact to match the heads of active threads.
   Both pools keep the same parts, steps, environment moves and marks.
   This proves safety and all four open comparisons for each fixed safe
   subtree and its mapped version.
3. `holed_map` adapts Krishnaswami’s P4 induction. Each real substitution
   is open-equivalent to the corresponding mapped program. A bind uses
   only specified exits, a fork checks both threads, and a loop uses the
   original invariant. `holed_weaken` permits the extra known name `a`.
   By closed adequacy and `forget_mapLocks`, both sides have the same
   scheduler outcome as the intermediate program after erasure.

`ctxEq_of_marker` exposes this argument for arbitrary hole signatures.
It assumes the source conditions W1, persistent actions, equivariance,
no invention of names, equivariant formula semantics and an inhabited
formula type. Both fillings must be valid. Each map must commute with
permutations, fix every satisfiable formula and recover its filling from
the same finitely supported family. That family need not be valid.
The standard model discharges these hypotheses. The impossible annotation
occurs only in the proof. The witness programs allocate satisfiable
invariants and the closed test is unchanged.

## Scope

The [open-context reflection theorem](../../../docs/ssa/guides/ssa-context-holes.md)
uses `Pool.Le` in the context itself, including at the bare hole. Its
conclusion is compatible with this counterexample. The three proofs here
cover the pinned inductive programs, recursive trees with explicit hole
nodes and syntactic contexts independently. They require no identification
of those context classes.

This refutes the proposed converse for the given observations. It does not
classify complete equational theories C0–C4 or decide variants that hide
formulas at open ends or require every allocated lock to be destroyed.
The environment need not use the conditional quiet move suggested in §6.4.

## Reproduce

From the repository root run

```sh
lake --wfail build +Silmaril.SSA.ConcurrentCompleteness.Thms
make check CHECK_TARGETS=+Silmaril.SSA.ConcurrentCompleteness.Thms
lake env lean -DwarningAsError=true Example.lean
```

Use this as `Example.lean`.

```lean
module
import Silmaril.SSA.ConcurrentCompleteness.Thms

open SSA SSA.ConcurrentCompleteness

example : Pool.Fill.CtxEq (Std.model ℕ).Mt (Std.thr ℕ).sem
    (Ref.regTy (label ℕ 0 1) (pre ℕ)) ∅
    (Ref.regFill (region ℕ 0)) (Ref.regFill (region ℕ 1)) :=
  ctxEq ℕ 0 1

example : TreeCtxEq (Std.model ℕ).Mt (Std.thr ℕ).sem
    (Ref.regTy (label ℕ 0 1) (pre ℕ)) ∅
    (Ref.regFill (region ℕ 0)) (Ref.regFill (region ℕ 1)) :=
  treeCtxEq ℕ 0 1

example : ¬ Ref.PoolEqAt (region ℕ 0) (region ℕ 1) (pre ℕ) :=
  (counterexample ℕ).2.2.2

example : ∃ O, (Std.model ℕ).Mt.withSched.out
    (run (St.init (Tree.forget ((region ℕ 1).den PUnit.unit)))) SepAlg.emp = some O ∧
    some (Nom.Res.mk {0} (0, (SepAlg.emp : Heap ℕ))) ∈ O :=
  region_returns ℕ 1 0

#print axioms SSA.ConcurrentCompleteness.not_complete
#print axioms SSA.ConcurrentCompleteness.tree_counterexample
```
