# Recursive contexts for concurrent SSA pools

**Neel Krishnaswami** designed the concurrent model and wrote its underlying
Lean development in *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [source and third-party notice](../../../NOTICES/KrishnaswamiSSA/README.md).
The specification is in `notes/concurrent/model.md` §5.12 and
`theorems.md` §6.2 E (P4). The argument in `proofs-pools.md` (P4)
leaves the limit of successive replacements unchecked.

The typing of recursive trees and the proof for a whole pool of recursive
calls are new. The proofs adapt Krishnaswami’s one-thread argument
(`lean/SSA/Thread/PoolLoopCong` through `PoolLoopCong6`) and his proofs
in `PoolSafe`, `PoolBeside`, `PoolResume`, `PoolReplace`, `PoolSeq`,
`PoolSync`, `PoolCong` and `PoolFork`. The original pool observations,
safety predicates and types of holes are unchanged.

## Statement and use

Import [`Silmaril.SSA.PoolTraces.Contexts.Thms`](../../../Silmaril/SSA/PoolTraces/Contexts/Thms.lean).
The namespace is `SSA.Pool.PoolTraces`. The
[definitions](../../../Silmaril/SSA/PoolTraces/Contexts/Defs.lean) use
Krishnaswami’s `Pool.HoleTy`, `Pool.Fill`, `Tree.dagger` and `Machine.SafeD`.

| Declaration | Meaning |
| --- | --- |
| `Head`, `body`, `plug` | Present a tree by an address type and a function from each address to its head. An action or hole has one successor address per result. Substitution uses the least solution of the recursive equations. |
| `plug_bot`, `plug_ret`, `plug_node`, `plug_hole` | Equations at the four kinds of head. In particular, a hole runs its filling and continues at the address selected by the returned value. |
| `plug_silent` | If every address in a set immediately returns another address in that set, substitution gives bottom at each of them. |
| `TypedHead`, `Typed` | The typing invariant `J Q Sp D a p` says which return and stop postconditions apply at address `a` with part `p` and known names `D`. Its proof checks one head at a time. |
| `plug_safe` | `Fill.Has` and the typing certificate give safety of the substituted tree for the original postconditions. |
| `plug_le`, `plug_equiv` | Two typed fillings ordered by `Fill.Le` or related by `Fill.Equiv` give trees related by `Pool.LeS` or `Pool.EquivS`. The empty stop postcondition specializes these results to `Pool.Le` and `Pool.Equiv`. |
| `Layer`, `Recursive`, `recursiveLe` | The more general proof principle. Each unfolding may sequence several shared or ordered prefixes and fork several times before recurring. |

The address type is nominal and can be infinite. There is no bound on
branching, the number of holes traversed, or the number of generations of
children. The source’s inductive `Pool.Holed` class is unnecessary here.
At a fork the parent acquires the handle. The child uses the empty **final**
return postcondition and the specified stop postcondition. A recursive
address inside the child is a continuation, so reaching it does not count
as a final return.

The certificate requires a common finite support for the bodies and fillings,
known addresses, and monotone postconditions. At a hole the precondition
holds on a subpart, and the continuation is checked on the framed exits.
Refinement and equivalence assume (W1), persistent machine actions,
equivariance of the machine and assertion interpretation, and no invention
of names. Safety alone needs none of these five laws. The theorem concerns
the source’s named pool observations. It makes no fairness, deadlock, or
contextual completeness claim.

## Why the infinite observations are preserved

The [proof modules](../../../Silmaril/Proofs/SSA/PoolTraces) separate finite
reachability from the two arguments requiring progress.

* `Layers` proves safety coinductively. A finite run is reproduced using
  finitely many source unfoldings followed by the target continuation.
* `Windows`, `Exchange`, `Sequences` and `Forks` adapt the original
  splitting and replacement arguments to a prefix whose return can name a
  continuation even in a child. `Stages` checks live threads and pending
  results. `Expand` and `Boundary` expand **all** live threads far enough
  to reproduce a given finite run and restore all pending returns together.
* For infinite coverage, `Infinite` closes a gate on recursive returns
  until a marked move occurs. Each new stage therefore extends one run by
  a segment containing such a move.
* For divergence, `Divergence` first reaches the required environment
  state, up to renaming. There the environment halts. `Productive` shows
  that, unless the target pool is already at bottom, sufficiently many
  unfoldings across its finite live set force a genuine pool step before
  the next recursive return. This gives one diverging run and permits
  renaming the final environment state back.

These arguments use the original coinductive `Sys.Inf` and `Sys.Div`.
They require neither compactness nor a bound on the number of live threads
over an infinite run. For named words and paired runs see
[Concurrent SSA pools and traces](ssa-pool-traces.md).

## Regression examples

[Children.lean](../../../Silmaril/Proofs/SSA/PoolTraces/Children.lean) checks
a cyclic context using the public header. The initial parent returns.
Each descendant runs the hole on the empty part, forks the next child,
and stops with its handle. The fillings must preserve the empty part on
return. This makes the distinction between the parent’s return and the
children’s stops explicit in the recursive example of `theorems.md` (P4).

A second example uses the natural numbers as addresses. When the hole at
each address returns immediately and advances to the next one, the
substituted tree is bottom everywhere.

## Checking

```sh
lake build --wfail +Silmaril.SSA.PoolTraces.Contexts.Thms +Silmaril.Proofs.SSA.PoolTraces.Children
```

In a module importing the header, inspect the transitive dependencies with
`#print axioms SSA.Pool.PoolTraces.plug_le` and likewise for
`plug_equiv`, `plug_safe` and `recursiveLe`.
