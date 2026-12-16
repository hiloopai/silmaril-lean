# Can closed scheduler observations recover the open pool?

**No.** In Neel Krishnaswami’s standard model, a region can allocate a lock
with invariant `emp` at level 0 or 1 and return that lock. The two regions
have the same closed scheduler outcomes in every recursive tree context and
every syntactic region context. The open pools differ even when the environment
makes no moves.

Krishnaswami wrote *ssa-v2*, including the calculus, scheduler, standard model,
pool order and adequacy theorem P6. See the
[public notice](../../../NOTICES/KrishnaswamiSSA/README.md) for attribution,
third-party provenance and revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
The counterexample, strictness proof and erasure results here are new.
They answer the first question of `notes/concurrent/theorems.md` §6.4 for
the observations of `notes/concurrent/model.md` §§5.5–5.6, 5.10 and 5.12.

## Two observations of the same allocation

Both closed regions start with `obs(⊤, ∅)` on the empty part. Both return a
fresh lock ℓ. The shared label allows the whole unheld lock at either level,
together with the original obligation token. The two invariant formulas have
the same meaning `{emp}`. Their level is part of the formula stored by the
pool. The proof works for any two natural-number levels and any infinite atom
type with decidable equality.

* The closed observer computes `M.withSched.out (run (St.init (Tree.forget c))) w`.
  Erasure replaces the new-lock argument by unit. It commutes with sequencing
  and least iteration. After substitution the *entire erased trees* agree,
  including branches of a fork and infinite paths. The result concerns the
  original outcome, including divergence and the fault alternative. The
  scheduler has no separate deadlock outcome.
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
| `TreeCtxEq`, `treeCtxEq_of_equiv` | §5.12 closed equality for [certified recursive tree contexts](../../../docs/projects/ssa-pool-contexts.md), and P6 under its original machine and formula hypotheses |
| `forget_plug`, `treeCtxEq_of_forget` | Equal erasures at every hole input give equal erasures at every address. The tree identity itself requires no safety or support hypothesis. |
| `forget_context`, `out_context` | The same identity through the calculus’s `CCtx.plug`, hence agreement for every environment and heap, even before restricting to typed region contexts |
| `pre_inhabited`, `typed`, `valid` | Concrete initial part, derivations in either mode with the empty extra equation set and no effect conversion, and both semantic validity premises |
| `allocation_ends`, `end_formula`, `formula_of_showsLe` | A precise invariant containing the empty part can be read from an open end. One direction of the open order suffices. |
| `treeCtxEq`, `poolEqAt_iff`, `tree_counterexample` | Closed agreement for all levels, open agreement exactly at equal levels, and the instance 0 versus 1 |

The recursive context is an arbitrary graph of return, bottom, action and hole
nodes. Its address may recur in a child. `TreeCtxEq` quantifies over the
typing invariant and the context’s own support, a token-free initial part,
a frame and their product. The proof of closed agreement also covers graphs
without a typing certificate. No open-environment test is among the premises
of the closed observer.

## Scope

The [open-context reflection theorem](../../../docs/projects/ssa-context-holes.md)
uses `Pool.Le` in the context itself, including at the bare hole. Its conclusion
is compatible with this counterexample. The pinned `Pool.Holed` inductive
grammar checks a continuation only on specified inputs. The erasure theorem
for explicit hole nodes alone does not establish `Pool.Fill.CtxEq` for that
grammar.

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

example : TreeCtxEq (Std.model ℕ).Mt (Std.thr ℕ).sem
    (Ref.regTy (label ℕ 0 1) (pre ℕ)) ∅
    (Ref.regFill (region ℕ 0)) (Ref.regFill (region ℕ 1)) :=
  treeCtxEq ℕ 0 1

example : ¬ Ref.PoolEqAt (region ℕ 0) (region ℕ 1) (pre ℕ) :=
  (tree_counterexample ℕ).2.2.2

#print axioms SSA.ConcurrentCompleteness.tree_counterexample
```
