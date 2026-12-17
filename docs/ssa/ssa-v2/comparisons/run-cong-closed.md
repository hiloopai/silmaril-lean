# Closed scheduler adequacy on valid runs

**(P6) holds for every compatible frame.** The five-clause SC order
`Pool.LeRet` implies fault-free inclusion of the scheduler's outcomes.
Mutual refinement gives equality. For `out⁺`, which also records possible
blocking, assume I0. For ordinary `out`, I0 is unnecessary.

**(P5) depends on which names the pool knows.** At a start tested by
`ValidRuns`, the pool computes the scheduler's answer. With arbitrary
initial tokens, substituting the tree triple into the old deadlock theorem
while keeping only its name bounds is false.

[Neel Krishnaswami][credit] designed *ssa-v2*, the two orders and
the scheduler. His `notes/concurrent/refinement.md` §§4.6, 4.13, 4.15
and `notes/concurrent/theorems.md` (P5)–(P6) at
`212a869c4e9041f8e76f2ae708ad5dfabe25f039` specify stage 2, row 7.
These independent Silmaril proofs date from 17 December 2026.
They use his [original out⁺ and stage 1 theorems](../krishnaswami-pool-contexts.md)
and the existing [SC simulation](closed-outcomes.md) and
[initialization proof](scheduler-adequacy.md).

## Proof index

Import `Silmaril.SSA.RunCong.Closed.Thms`. The following names are in
`SSA.Pool`. All scheduler comparisons use equivariance. The stop post
is empty for the main thread. Children may remain live, fork and stop.

| Claim | Public theorem and premises |
| --- | --- |
| [Simulation][sim] | `RelRuns.iff_related` identifies Krishnaswami's `Corr`, fitting whole, known run-token ids and `Valid` with the invariant on stationary prefixes. `.forward` realizes each fresh step, allowing retirement before join. In `.backward`, a silent step strictly decreases the live count. |
| [P5 at a fitting start][p5] | `exitsTo_closed_iff_runs` retains the actual binders. `diverges_closed_iff_divAt_runs` includes bottom and infinite steps. `blocked_closed_iff_stuckAt_runs` and `ValidRuns.outPlus_closed` use I0. No W1 or separate scheduler fault premise is needed. |
| [P5 at the original name set][names] | `RelRuns.of_whole` allows part and frame names in `D ∪ supp w` under W1, with main and run-token ids in `D`. For token-free inputs, `ValidRuns.outPlus_of_join` needs only the main id in `D`, W1 and I0. |
| [P6 in every frame][p6] | `LeRet.out_closed_runs` and `EquivRet.out_closed_runs` use `NoInvent`. `.outPlus_closed_runs` adds I0. The order supplies both triples. No W1, formula inhabitant or initial support bounds are needed. |
| [Exact condition without I0][transfer] | `LeRet.outPlus_closed_runs_iff` at a named fitting start requires that a reachable empty base action below imply joint deadlock or a reachable empty action above. `LeRet.outPlus_at_runs` also accepts nonempty initial tokens. |

The successful answer in P5 is `some (closedPlus …)`. Inside that set,
`some (some r)` is a nominal exit, `some none` is divergence and `none`
is blocking. An outer `none` would mask the whole set with a fault.
The indexed main return post is retained throughout the simulation.
With `NoInvent`, `exitsTo_closed_iff_ends_runs` recovers the private
names from the final result and state outside the initial reservation.
This lets the order transfer the exact result via its ends clause.

Apply P6 to a filled context once its two trees are related. Congruence
of the hole formers is the separate row 6. For the non-atomic RA overlay,
[existing results](closed-over-plus.md) transfer the erased observations
at a current view. No comparison of raw RA histories follows here.

## Why the name bounds differ

The [tree triple][valid] tests every larger eligible start, which must
name the owned part and the still frame. The scheduler answer is independent
of the initial reservation. Thus P6 can first add both supports and a
main id. P5 compares a pool **at a specified reservation**. Under W1
the support of a product is the union of the two supports. The first pool
step already avoids the state support and adds it to the next reservation.
Starting with those names known leaves every subsequent index unchanged.

[The token example][token] shows why the ids alone do not suffice.
The main id is 0. Its part carries an exclusive run token with key 1
and a formula mentioning 2. The heap and both tables are empty. The
first lock guards the empty resource. The second asks for token 1
whose stored name differs from the first lock's name.

Every eligible start reserves 2, so the first allocation avoids it.
At `{0, 1}` the first lock can instead be named 2. Exclusivity then
prevents the second allocation. The pool is stuck although the scheduler,
which erases the formulas, can neither fault nor block.
`TokenNames.reserved`, `.counterexample` and `.not_valid_here`
check the old bounds, tree validity and failure of state validity.
The interpretation is precise and equivariant. In particular, this
example does not contradict (P5) from `Valid` at that very state.

## Public clients

[The examples][examples] also compute Krishnaswami's N6, a fork/join
[excluded by every nodewise safety post](natural-order.md), and specialize
the [empty-action counterexample](closed-outcomes.md#why-i0-matters)
to the original `LeRet` and `outPlus`. I0 excludes `some ∅` for base
actions. It permits a faulting action, whose result would be `none`.

```lean
module
import Silmaril.SSA.RunCong.Closed.Examples.Thms

open SSA SSA.Pool SSA.Nom SSA.SepAlg SSA.RunCong.Closed

example (l : ℕ) {f w : Heap ℕ} (j : Join (Heap.single l (.num 0)) f w) :
    (Std.modelD16 ℕ).Mt.withSched.outPlus
      (run (St.init (Refinement.NaturalOrder.N6.program l).forget)) w =
        some {some (some (Res.mk ∅ (PUnit.unit, w)))} :=
  Examples.n6_outPlus j

#print axioms SSA.Pool.LeRet.outPlus_closed_runs
#print axioms SSA.RunCong.Closed.TokenNames.counterexample
```

Build the examples, run [the client][client] and replay the full import.

```sh
m=Silmaril.SSA.RunCong.Closed.Examples.Thms
lake build --wfail "+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/run-cong/Closed.lean
lake env leanchecker --fresh "$m"
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[sim]: ../../../../Silmaril/SSA/RunCong/Closed/Simulation/Thms.lean
[p5]: ../../../../Silmaril/SSA/RunCong/Closed/Adequacy/Thms.lean
[names]: ../../../../Silmaril/SSA/RunCong/Closed/Names/Thms.lean
[p6]: ../../../../Silmaril/SSA/RunCong/Closed/Thms.lean
[transfer]: ../../../../Silmaril/SSA/RunCong/Closed/Transfer/Thms.lean
[valid]: ../../../../Silmaril/SSA/KrishnaswamiValidity/Thread/PoolValid/Defs.lean
[token]: ../../../../Silmaril/SSA/RunCong/Closed/TokenNames/Thms.lean
[examples]: ../../../../Silmaril/SSA/RunCong/Closed/Examples/Thms.lean
[client]: ../../../../tests/ssa/run-cong/Closed.lean
