# A free lock that justifies its own copy

**Use the [released correction][new] for S4.**
[Neel Krishnaswami][notice] proved [guarded preservation][close]
and standard SC loop uniformity [on runs][unif] and
[with thread-by-thread safety][seg]. These results use the revised
invariant at `7f394f5c8c21de5007736dc2c4e6437b224cf017`.
The [model guide][model] covers
`1eabe0e321b0c303a8405ad3c13431e4d40012a0`, with the same Lean tree.

In SSA-v2, `notes/concurrent/refinement.md` §4.15, Krishnaswami
identified a failure of (I4) in the [earlier statements][old] at
`76b54c824fea5b0eb3c6009760bf49f7014a9c18`.
The following are independent Silmaril results about those
published statements.

* [`S4KeepOk`][inv] requires entry, the guards for matching and
  preservation of the specified invariant at **every** qualifying
  match of a guarded real step or move. One reachable release
  refutes the move conjunct and hence the whole proposition.
* [`FwdRunOk`][run] asks for **some** relation strengthening the
  historical `FwdAt`, admitting the specified starts and providing
  **some** match for each guarded transition. It holds for arbitrary
  parameters under the original hypotheses.

## One real release, two ways to match it

The [instance][defs] takes the machine and signature from
`Designated.SC.Std.model ℕ`, with ownership `Heap.dom` and a
**custom formula interpretation**. The ordinary heap is empty in
the displayed states. Formula `n` denotes the
singleton containing an unheld quarter of lock `n`, with formula
`n` recorded in the cell. It is precise and equivariant. The two
loop bodies are identical and the feedback map is the identity. A
still observer holds the unheld half of lock 0 throughout. Thread 1
has no join token.

| Transition | Real round | Lazy round and rest |
| --- | --- | --- |
| Entry | Thread 1 owns the held half. The table records a held lock. | Same round, empty rest. |
| Return | The held half and a feedback value go to the outbox. | Same return. |
| Resume | The outbox is consumed. Thread 1 in the rest is about to release. | Same resumption. Both stage invariants hold here. |
| Release | The table takes an unheld quarter. Thread 1 retains an unheld quarter and is ready to return. | A single unmarked move defers the release. The round table still says held. The rest has a free copy with the deposited quarter and a thread with the other quarter. |

In the [theorem header][api], `hypotheses` proves all seven fields of
[`S4Hyp`][guards]. These cover the forward and environment hypotheses,
the given-name chain property, guarded S3 for every required observer
and its parameters, the loop hypotheses including validity of both
bodies, refinement on supported invariant inputs and the round postcondition.
`initial_stage`, `reached` and `before_release` justify the prefix.
Given the revised weak relation and invariant, `previous_of_held`
transfers the invariant when the real outbox is empty and every real
lock is held. The proof shows that the stored rounds see that same
lock table.

`release_data`, `real_move` and `old_match` check the products,
labels, fits, nonempty residual pool and empty outboxes. Both
name sets `B` and `N` are empty. The reservation stays at
`{0, 1}`. The lazy suffix has length zero, the permutation stays
the identity and `PreLink.refl` relates the empty prefixes.

## Where preservation fails

The second disjunct of [`FwdAt.dirty`][oldfwd] uses lock 0 itself.
The deposited quarter contains cell 0 and the copy is free and
nonprivate. The product of the round's owned slots, computed with
the liberal observer's part, already contains the observer's half.
The empty take chain (`RawChain.nil`) therefore exposes cell 0.
`not_noExp` contradicts the current-state field `i4k` of every
candidate invariant, independently of the stored frames.
`not_move` and `not_keep` are closed negations of the two historical
propositions for this instance.

The proof does not assert a failure of the stored-round test
`S4I4` by itself. It leaves the historical [`S4DkI4Ok`][guards]
leaf undecided. That implication also requires a post-move frame,
a transition between the lists of rounds, and the other indicated
preservation properties. This example uses neither a two-lock cycle
nor a collision between a lock and a stopped thread.

`rank_zero` proves the revised share condition with constant rank
zero. The witness is the **thread** slot, so no strict increase in
rank is required. `revised_weak` proves the entire weak relation,
yet even the revised exclusion of lock cells fails (`not_cell_noExp`).
The strong relation additionally requires [`CpReason`][fwd].
A finite justification must end at a release mentioning a name in
`wait ∪ env.free`. This set is empty. Thus `no_reason` rules out the
displayed endpoint for the revised strong relation.

`different_match` applies revised S3 and S4 to the same real release.
It gives an unmarked move and finite unmarked suffix to a **different**
lazy endpoint with the revised relation and invariant. It does not
specify the suffix or assert uniqueness.

## Progress survives

`historical_run` uses the revised step and move proofs for the
quantified observer premise of [`fwdRunOk`][stage]. It reuses the
resulting relation, entry and matching witnesses unchanged.
[`FwdAt.previous`][compare] proves that the relation also strengthens
the old `FwdAt`. This proof works for arbitrary model parameters
admitted by the historical statement and does not assume
`AllHeld`. There is no claim of a failure with the designated
standard formula interpretation or of a failure of uniformity.

```lean
module

import Silmaril.SSA.StageSelfLock.Thms

open SSA SSA.StageSelfLock

example : V76b54c82.SC.Pool.S4Hyp M sem E Heap.dom D Rs F Jr J J D body body id ∧
    V76b54c82.SC.Pool.FwdRunOk M sem E Heap.dom D Rs F Jr J J D body body id ∧
    ¬ V76b54c82.SC.Pool.S4KeepOk M sem E Heap.dom D Rs F Jr J J D body body id :=
  ⟨hypotheses, historical_run, not_keep⟩
```

The [named client][client] also tests the qualifying move and the
revised alternative. With this topic in the project, run

```sh
lake build --wfail +Silmaril.SSA.StageSelfLock.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/StageSelfLock/Client.lean
lake env leanchecker --fresh Silmaril.SSA.StageSelfLock.Thms
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 StageSelfLock
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[old]: ../krishnaswami-76b54c82.md
[new]: ../krishnaswami-7f394f5c.md#which-earlier-premises-failed
[close]: ../../../../Silmaril/SSA/Krishnaswami7f394f5c/Thread/PoolLazyS4KClose/Thms.lean
[unif]: ../../../../Silmaril/SSA/Krishnaswami7f394f5c/Std/UnifStd/Thms.lean
[seg]: ../../../../Silmaril/SSA/Krishnaswami7f394f5c/Std/UnifStdSeg/Thms.lean
[model]: ../current-model.md
[defs]: ../../../../Silmaril/SSA/StageSelfLock/Defs.lean
[api]: ../../../../Silmaril/SSA/StageSelfLock/Thms.lean
[client]: ../../../../tests/ssa/StageSelfLock/Client.lean
[inv]: ../../../../Silmaril/SSA/Krishnaswami76b54c82/Thread/PoolLazyS4Inv/Defs.lean
[run]: ../../../../Silmaril/SSA/Krishnaswami76b54c82/Thread/PoolLazyS4/Defs.lean
[guards]: ../../../../Silmaril/SSA/Krishnaswami76b54c82/Thread/PoolLazyS4K/Defs.lean
[oldfwd]: ../../../../Silmaril/SSA/Krishnaswami76b54c82/Thread/PoolLazyFwd/Defs.lean
[fwd]: ../../../../Silmaril/SSA/Krishnaswami7f394f5c/Thread/PoolLazyFwd/Defs.lean
[stage]: ../../../../Silmaril/SSA/Krishnaswami7f394f5c/Stage/Thms.lean
[compare]: ../../../../Silmaril/SSA/Krishnaswami7f394f5c/Comparison/Thms.lean
