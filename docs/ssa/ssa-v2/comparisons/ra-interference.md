# Interrupted RA refinement with arbitrary reads and writes

**[Neel Krishnaswami][notice]**, *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`,
`notes/lab-assertions-par.md` §9.5(a–c,g), asks how the
[original framed refinement order][order] compares with closed traces.
These are **new Silmaril proofs** for the [alternating language][sequence].
The trace semantics is due to **Yotam Dvir, Ohad Kammar and Ori Lahav**,
[*A Denotational Approach to Release/Acquire Concurrency*][paper],
ESOP 2024, [full version][full], Fig. 5, Table 1 and §§6–7.

**All-history exact refinement implies inclusion of the entire abstract
denotation. Concrete inclusion fails already at two locations.**
With one location both inclusions hold. Neither inclusion implies exact
refinement, even if both are known.

## What is compared

Use namespace `SSA.RAInterference`. The implementation is `p` and the
specification is `q`. Both are the existing [`RARelease.Sequence.Prog`][prog],
decision trees with return, acquire and release at locations in `Fin n`.
All later operations and the result can depend on the replies. Each path
is finite. There is no bound on alternations or interruptions.

| Order | Observations and assumptions |
|---|---|
| `(raW ℕ V).Refines p.tree q.tree (RADKL.compatible n V)` | Original exact outcomes on all represented parts and all compatible frames. The part owns the histories and one reader. Require nominal payloads and results and finite payload type `V`. |
| `Matches p q` | On **every** valid finite rational history and every downward starting view, each uninterrupted run of `p` has a run of `q` with the same complete final memory, reader and result. The [existing equivalence][sequence] connects this premise to the framed order. The rational proofs need no nominal or finiteness instances. |
| `Traces.Incl` | Compare the **same** starting and closing views, ordered list of input/output memories, and ground result. Every local addition is visible. The environment may add messages at any key between transitions, including messages referring to earlier local writes. |

The [memory conditions][reads] include disjoint open-left, closed-right
segments, downward views and minimality on points-to cycles. We use the
existing [concrete and abstract rewrites][rules]. The abstract denotation
applies Tighten, Absorb and Dilute retroactively to the concrete denotation.
The identification with compositional abstract closure is DKL Lemma 7.4,
a published result outside this Lean proof. This comparison concerns the
older §9.5 order. It does not cover the later run orders, parallel terms,
allocation, loops or the Sail machine.

## Public results

| Import under `Silmaril.SSA.RAInterference` | Theorems |
|---|---|
| [`Thms`][placed] | `concrete_iff` characterizes membership by trace validity and `Placed`. `concrete_incl_iff` gives the exact inclusion test. |
| [`Exact.Thms`][exact] | `exact_test` constructs one uninterrupted evaluation for a given exact interrupted path, independent of `q`. `matches_interrupted` places the same trace in `q.concrete`. |
| [`Abstract.Thms`][abstract] | `abstract_generators`, `abstract_incl_iff`, `matches_abstract` and **`refines_abstract`** cover all interruptions. `single_iff`, `single_concrete` isolate the case of at most one key. |
| [`Boundary.Thms`][boundary] | `reuse`, `Boundary.refines`, `separates`, `not_included`, `abstract_repair` and `converse_fails` distinguish the orders. |
| [`Examples`][examples] | `Examples.pipeline` uses two replies and a further release and acquire. `one_key` uses the framed forwarding law with a continuation. `strict` checks the same observation across models. |

## Why the concrete implication fails

Both programs acquire key 0 and send the reply to key 1.
`cache` returns the first reply. `reload` returns a second acquire at 0.
In an uninterrupted run the release leaves coordinate 0 unchanged.
Repeating the first acquire is always possible and changes nothing.
This proves `Matches cache reload` globally, including on stale histories.

In the [witness][witness] both keys initially contain false at time 0.
The first transition is passive and the first read returns false. The
environment adds true at key 0, time 1. Closed bind permits the view
to advance before the release. The second transition sends **false**
at key 1 with published view **(1, 1)**. Now only true is readable at 0.
The concrete `reload` cannot produce this trace with result false,
even after any concrete rewrites. In the abstract model it can publish
**(0, 1)**, read false and allow the closing view to advance. Tighten
can restore **(1, 1)** in the recorded message.

At one key every release overwrites the entire view, so this obstruction
is impossible. For the converse, `discard` acquires and returns false
regardless of the reply. Pure return can match every closed trace but
cannot match an exact run that advances the reader.

## Proof of the abstract implication

1. [`Placed`][placement] accounts for every local addition before moving
   to the next transition. Reads can use only messages already present.
   Releases may publish larger views. The [seven concrete rules][transport]
   preserve placement, including Condense across a prefix. In reverse,
   a [predecessor view][previous] realizes each release. A dependency on
   a later local write would force a nonminimal cycle. Rewind, Stutter
   and Mumble reconstruct the denotation.
2. [`Executes`][exec] requires exact view updates at releases. Reads
   join the current and published views. The closing delimiter may
   exceed the final view. [Normalization][normalize] lowers each
   publication and replays the suffix by Loosen. Weaker views preserve
   causality and minimality. Tighten restores the original records in
   reverse order. Thus exact paths generate the abstract denotation.
3. Simply moving all environment messages to the opening can leave a
   reference to a missing local write. The [test construction][test]
   instead interpolates downward views one coordinate at a time.
   Upper halves of occupied intervals carry copies of the values with
   strengthened views in a valid opening history. Lower halves remain
   free for local releases. Decoding either half gives the real endpoint.
4. Exact matching fixes the fresh messages in the test's final memory.
   Strict growth of published views fixes their order. [Replay][replay]
   postpones the specification's reads until the next required local
   release or the last snapshot. A copy installed for a later phase
   would exceed the view of that release. The readable values are
   therefore available in time. This yields concrete inclusion for
   exact paths and abstract inclusion after closure.

The synthetic opening can differ from the actual opening. The
[one-opening counterexample][sequence] explains why testing just the
latter, even with all its clocks and frames, is insufficient.

## Reproduce

```sh
lake build --wfail +Silmaril.SSA.RAInterference.Examples
lake env leanchecker --fresh Silmaril.SSA.RAInterference.Examples
lake env lean -DwarningAsError=true Client.lean
```

Save this public client as `Client.lean`.

```lean
import Silmaril.SSA.RAInterference.Examples

open SSA SSA.RARelease.Sequence SSA.RARelease.Traces SSA.RAInterference

theorem alternating {n} {p q : Prog n Bool Bool}
    (h : (raW ℕ Bool).Refines p.tree q.tree (RADKL.compatible n Bool)) :
    Incl p.abstractDen q.abstractDen := refines_abstract h

theorem interrupted_reload :
    ¬ Boundary.reload.concrete Boundary.interrupted false ∧
    Boundary.reload.abstractDen Boundary.interrupted false :=
  ⟨Boundary.separates.2, Boundary.abstract_repair⟩

#print axioms alternating
#print axioms interrupted_reload
#print axioms SSA.RAInterference.Examples.pipeline
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[order]: ra.md#what-the-orders-compare
[sequence]: ra-sequence.md
[reads]: ra-dkl.md
[paper]: https://doi.org/10.1007/978-3-031-57267-8_5
[full]: https://www.cs.tau.ac.il/~orilahav/papers/esop24full.pdf
[prog]: ../../../../Silmaril/SSA/RARelease/Sequence/Defs.lean
[rules]: ../../../../Silmaril/SSA/RARelease/Traces/Defs.lean
[placement]: ../../../../Silmaril/SSA/RAInterference/Defs.lean
[placed]: ../../../../Silmaril/SSA/RAInterference/Thms.lean
[exec]: ../../../../Silmaril/SSA/RAInterference/Exact/Defs.lean
[exact]: ../../../../Silmaril/SSA/RAInterference/Exact/Thms.lean
[abstract]: ../../../../Silmaril/SSA/RAInterference/Abstract/Thms.lean
[boundary]: ../../../../Silmaril/SSA/RAInterference/Boundary/Thms.lean
[witness]: ../../../../Silmaril/SSA/RAInterference/Boundary/Defs.lean
[examples]: ../../../../Silmaril/SSA/RAInterference/Examples.lean
[transport]: ../../../../Silmaril/Proofs/SSA/RAInterference/Rules.lean
[previous]: ../../../../Silmaril/Proofs/SSA/RAInterference/Predecessor.lean
[normalize]: ../../../../Silmaril/Proofs/SSA/RAInterference/Normalize.lean
[test]: ../../../../Silmaril/Proofs/SSA/RAInterference/Synthesis.lean
[replay]: ../../../../Silmaril/Proofs/SSA/RAInterference/Replay.lean
