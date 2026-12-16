# A feedback map that forgets a name

**Neel Krishnaswami** designed the concurrent calculus and wrote the pool
semantics in *ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [source notice](../../../NOTICES/KrishnaswamiSSA/README.md) and
`notes/concurrent/equations.md` §4.6, `fix-unif`. This example and
its proofs are new.

## What fails

Suppose the two ways around a square agree at every admissible loop entry.
On one side the first body runs, then its next state is mapped by `τ`.
On the other side the second body runs at the mapped entry. Does the
first loop refine the second? **No, even for an equivariant projection.**
The bodies agree for all four pool observations. Both loops are safe.
Only the first can diverge from the initial entry in an empty, still
environment.

Krishnaswami's later results locate the boundary.

| Source in `lean/SSA/Thread/` | Result |
| --- | --- |
| `PoolUnif.lean`, `80af2fe13a635dcfe2aaed09ec869b06abf3b19f` | Finite observations transfer in either direction of the corresponding round inclusion. |
| `PoolUnif2.lean`, `a71b579832bf8f7b353cd4e1b8583e1b9f59672a` | Reverse inclusion allows name loss. Forward inclusion uses `KeepsNames` and a supported invariant. |
| `PoolUnifEq.lean`, `8d5fdbb09a099ed47c9c1ea9c8b8d451248764c4` | At the label level `CEqLab.fixUnif_pool` uses purity and name retention. |

The counterexample rules out simply deleting `KeepsNames` from the
forward pool theorem under `PersAct`. It does not refute the restricted
theorems, establish failure under `LocalAct`, or exhibit a pair of
typed label terms. The separating observation is `DivAt`. The example
does not separately claim that `Infs` distinguishes these two loops.

## Why one round agrees

An entry consists of an index and a private name. The map keeps the index.
A round makes a fresh cell, forks a blocked child that owns the cell and
keeps the handle. The child has a node with no outcomes. It is never at
bottom. The cell holds either the predecessor's name or a rank, an
inductively generated tree with countable branching. The mapped body
can only issue a rank. Consecutive ranked cells must descend to an
immediate subtree.

In a single projected round the fresh key never reaches the environment.
Replace a linked cell by a rank that has every rank used in the witness
as a child. Such a rank exists even for an infinite witness, because
each individual run visits at most countably many states. A neighboring
linked successor would need the hidden key. The proof removes the owning
slot to show that the environment and the rest of the pool remain
supported without that key. Thus the replacement fits throughout this
particular run. The reverse simulation can copy each rank directly.

In the original loop the key feeds the next round. It can extend the
chain indefinitely, alternating allocations and forks. The mapped loop
would need an infinite descent from the very first rank. Well-foundedness
excludes this. The proof allows arbitrarily branching named environments
and assumes no compactness.

## Lean API

The namespace is `SSA.Pool.PoolTraces.Uniformity`.
Import the [pinned header](../../../Silmaril/SSA/PoolTraces/Uniformity/Thms.lean)
or the [revised header](../../../Silmaril/SSA/PoolTraces/Uniformity/Revised/Thms.lean).

| Declarations | Role |
| --- | --- |
| `w1`, `persistent`, `equivariant`, `noInvent`, `equivSem`, `precise`, `notLocal` | Machine assumptions and the failure of stronger local enabling. |
| `entriesSupported`, `entriesMono`, `linkedSupported`, `rankedSupported`, `forgetSupported`, `forgetEntry`, `initialEntry` | Invariants, map, parameters and a valid starting point. |
| `dropsNames` | No finite enlargement of the parameters gives name retention on the invariant. |
| `linkedSafe`, `projectedSafe`, `rankedSafe`, `square` | Safety for any exit postcondition and equivalence of the projected bodies at every entry. |
| `linkedLoopSafe`, `rankedLoopSafe`, `linkedDiv`, `rankedNoDiv`, `notLe` | The safe iterations violate forward inclusion and hence equivalence. |
| `safety_iff`, `le_iff`, `squareRev`, `notLeRev` | Precision transports the example to Krishnaswami's revised safety predicate via the [existing comparison](../../../Silmaril/SSA/KrishnaswamiRevised/Compatibility/Safety/Thms.lean). |

## Reproduction

```sh
lake build --wfail +Silmaril.SSA.PoolTraces.Uniformity.Thms +Silmaril.SSA.PoolTraces.Uniformity.Revised.Thms
```

In a file importing the revised header, run
`#print axioms SSA.Pool.PoolTraces.Uniformity.square` and likewise for
`linkedDiv`, `rankedNoDiv`, `notLe`, `squareRev` and `notLeRev`.
