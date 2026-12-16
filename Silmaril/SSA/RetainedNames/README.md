# Shared locks when names outlive ownership

**Neel Krishnaswami** devised the models, the hidden-pointer example and
the proposed pool invariant in *ssa-v2*,
`notes/lab-assertions-par.md` §§7.5, 8.4–8.8, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [attribution and terms](../../../NOTICES/KrishnaswamiSSA/README.md)
and the [public port](../../../docs/ssa/guides/ssa-krishnaswami.md).
This topic adds proofs of the §8.8 pool proposition and the scheduled
parallel rule. It leaves the pinned formalization unchanged.

## Result

A thread can give up a heap and retain a pointer into it. A later
acquisition can return that same pointer. The parallel rule is sound for
two threads whose local triples hold with **every initial finite set of
known names**. The heaps protected by a lock may contain names absent
from its assertion.

Import `Silmaril.SSA.RetainedNames.Thms` and open
`Silmaril.SSA.RetainedNames`. The original declarations live in `SSA`.

| Claim | Public API |
| --- | --- |
| §8.8, one shared step with an arbitrary external frame | [`node_safe`, `project_step`](Projection.lean) |
| §8.4 (a)–(c) with §8.8 local triples | [`pool_reaches`, `pool_exits`](Pool.lean) |
| §8.6, partial triple for the scheduled parallel tree | [`scheduler`, `inter_triple`, `inter_triple_supported`](Thms.lean) |
| §7.5, frame compatibility and the limits of cancellation | [`known_room`, `merge_known`, `roundTrip_ne_ret`](RoundTrip/Thms.lean) |
| §§8.4 and 8.8, repeated acquisition of a hidden pointer | [`TwoReads.after_release`, `retained`, `local_faults`, `shared_faults`, `no_triple`](TwoReads/Thms.lean) |

## Two readings of one tree

[`Context`](Defs.lean) assigns a family and a single nameless reply
(usually unit) to each lock. One sort of `SSA.knownSig` per lock keeps
identifiers distinct even if their assertions coincide.
`Acts (Allowed M L)` checks all branches. Lock arguments must be the
designated families. Ordinary actions must satisfy the pinned
`PersAct` frame and movement conditions. The base machine must satisfy
`NoInvent` (I8), and heap support must distribute over joins (W1).

* Locally, use `M.withKnown El`, with precondition `kn P` and
  postcondition `knPost Q`. A thread keeps its own exclusive `Kn.some K`.
  Acquiring a heap adds its names to K. Releasing it also adds its names,
  including any previously private ones. Ordinary steps keep K.
* Globally, [`shared M L`](Reading.lean) abbreviates the pinned
  `lockMachine (locks M L)`. Only the heap and free-lock component are
  present. Acquire blocks while held. Release is unconditional. Neither
  changes the global heap. `LockInv` accounts for one heap per free lock
  and the surplus from release to an already-free lock. `untracked`
  supplies the local operations required to construct `Machine.Locks`.
  The pool proof needs no client triple in that reading.

For `pool_reaches` and `pool_exits`, D supports both initial trees and
postconditions and contains the initial state's names. The pinned pool
runs avoid D and earlier binders. At each prefix both heads are
fault-free, the original frame is intact, and the two owned parts and
the shared invariant account for the rest. Each returned thread
satisfies its postcondition, even if its peer continues.

For `inter_triple`, supply base equivariance, finite supports for the
trees and postconditions, and closed lock assertions as in §8.1.
`inter_triple_supported` also permits named assertions sharing a finite
support. This strengthening uses `shared_step_eq` and
`invariant_support`. The scheduled triple covers arbitrary exits by
choosing an equal nominal outcome fresh for the frame and postcondition.
It does not require the raw names in every representative to be fresh.

## Why changing frames works

The outline in §8.8 leaves (J3) at acquire unchecked. The proof keeps
a finite support I for each thread's tree, owned heap and K. Its private
names in I outside K avoid the other support and the whole shared part.
Initially both sets K can be D because the local triples quantify over K.

An ordinary step projects to the empty frame by `PersAct.move`.
At acquire, `BigStar.erase` splits off the incoming heap. Any incoming
name already live in the thread is known. The other names outside the
family's support and K bind in the **local** step, although the
**shared** step binds nothing. At release, local safety supplies a
heap to give back. Both transfers update K. The proof checks the local
continuation in the empty frame throughout, so no step requires a
new local binder to avoid the heap from which it came. See the
[projection](../../Proofs/SSA/RetainedNames/Projection.lean) and
[pool invariant](../../Proofs/SSA/RetainedNames/Pool.lean).

## Examples and boundaries

Krishnaswami's [`Model/LockNames`](../Krishnaswami/Model/LockNames/Thms.lean)
already refutes unrestricted fresh inhale and checks the §8.7 reading
with unrestricted `take`. [`Par/Known`](../Krishnaswami/Par/Known/Thms.lean)
proves the local §8.8 laws, including preservation of I8.
The new [public-import examples](Examples.lean) use the same two-cell
list and `Machine.twice`. After the first release the owned heap is
empty, yet every finite support of the continuation contains the hidden
pointer. The faulty client fails in both readings, even with K initially
empty. Two clients that simply acquire and release this same lock have
a shared triple and a possible scheduled exit.

Changing only K leaves `room` unchanged. Krishnaswami's
[`Cov.merge_left`](../Krishnaswami/Par/Merge/Thms.lean) therefore
applies to the compatibility test. In the actual local machine, if
a guard heap contributes a name outside K, `take; give` and an immediate
return have distinct `out` values even modulo renaming.

This is partial correctness. The machine has no owner check, fairness
or deadlock guarantee. The proof does not establish §8.5 contextual
equality, a quotient discarding unused known names, or a rule for
dynamically spawning pools. Precision is used to build the example's
local release triple. The general pool theorem needs the local triples
and does not separately require uniqueness of the heap split.

## Reproduce

From the repository root, with its pinned toolchain and dependencies, run

```sh
lake build --wfail Silmaril.SSA.RetainedNames.Examples
lake env lean -DwarningAsError=true Silmaril/SSA/RetainedNames/Examples.lean
```

To inspect the transitive axioms of the main result and example, put
the following in a Lean file and run `lake env lean` on it.

```lean
import Silmaril.SSA.RetainedNames.TwoReads.Thms
#print axioms Silmaril.SSA.RetainedNames.pool_reaches
#print axioms Silmaril.SSA.RetainedNames.inter_triple_supported
#print axioms Silmaril.SSA.RetainedNames.TwoReads.local_faults
#print axioms Silmaril.SSA.RetainedNames.TwoReads.two_roundTrips
```
