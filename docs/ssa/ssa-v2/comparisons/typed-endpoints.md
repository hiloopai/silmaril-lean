# Typed equality preserves the observer’s stuck endpoints

[**Neel Krishnaswami**][credit], *ssa-v2*, revision
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`.
In *The concurrent calculus: refinement and equality, an inventory and
the options*, `notes/concurrent/refinement.md` §4.4 (lines 714–733),
Krishnaswami sketches how to add a fifth observation to
[`theorems.md` P7][p7] and [P9(a)][p9] in the same directory.
Those links lead to his public four-clause Lean statements.

**Both implications hold if every defined action has an outcome (I0).**
A finite run to joint deadlock on one side can be matched with the
**same observer, initial state and final observer state** on the other.
The two runs can have different lengths, known names and final pools.
With binary choice and a nonempty result type, under the machine laws
below, either implication as a universal theorem also forces I0.

## Using the bridges

Import `Silmaril.SSA.Refinement.TypedEndpoints.Thms`.
The [theorems][main] are in `SSA.Refinement.TypedEndpoints`.
They use the sequentially consistent (SC) semantics in the public ports.
The fifth observation is Krishnaswami’s [`Pool.StuckAt`][stuck].
At the endpoint some thread remains, none is at bottom and neither
the pool nor its observer can step. A single waiting thread alongside
an enabled sibling or observer does not suffice.

| Premise | Result |
| --- | --- |
| P7. `M.TEqRev sem Q Sp s c d p`, monotone return and stop posts | `showsStuckS_of_teq` gives the new directed clause on unbounded trees. `order_of_teq` gives all five on the safety domain. `equiv_of_teq` gives both directions on the [no-fault domain](no-fault.md). |
| P9(a). `M.AgreeNom s a b p.1` for base trees, with known supports and both embeddings safe | `equiv_of_agreeNom` compares `Tree.thrF a` and `Tree.thrF b` in both directions. Tokens are unrestricted. The empty stop post gives the return-only case. |
| One-way refinement of first segments with identical ends, including suspended thread nodes | `order_of_cut` gives all five clauses for the safe trees. |
| Either equivalence, at a named fitting start with permitted stop token | `stuckAt_iff` gives equivalence at each specified endpoint. `stuckAt_setThr_iff` allows live siblings when the original pool is fault-free. |

The bridges use infinite names, the nominal separation law W1,
equivariance of the machine and assertion interpretation, `NoInvent`
and `∀ a w, M.step a w ≠ some ∅`. An action can still be undefined
(`none`). Nodewise safety excludes faults on the runs in question.
P7 and the replacement with siblings also use persistence of each
action. P9(a) itself needs neither persistence nor monotonicity of
`Sp`. Neither forward bridge needs a scheduler action or an inhabited
result type. The conclusion concerns possible observations, with no
fairness or termination requirement. The [fork-past law](reorder.md)
separately requires totality of the region being moved.

With no thread nodes at all, [run validity and I0 exclude every stuck
endpoint](base-progress.md). This corollary of §§4.4 and 4.8 also covers
divergent trees.

## The finite step in §4.4

1. `stuck_through_end` splits the witnessing run at a first-segment
   end. Otherwise the good singleton would still have an enabled base
   action by safety, I0 and fresh choice of bound names.
2. Krishnaswami’s `end_rel` matches the end up to a permutation.
   Equal returns give the same remaining tree. At a thread node,
   `order_of_thr` uses comparisons on the parts that the node gives.
   Fork uses both continuations. A shared head can wait before any
   continuation runs.
3. [Replay][replay] may temporarily rename the endpoint. A name made
   by the matching prefix could otherwise collide with one made in the
   suffix. `splice_stuck` joins the runs and applies an inverse
   permutation fixing the initial names to recover the original endpoint.
4. [Truncation][finite] keeps one extra thread-node level at every live
   endpoint of the finite run. This preserves the roots needed to test
   deadlock. `showsStuckS_of_trunc` then lifts the result on positive
   truncations to the whole trees. The old P7 supplies both infinite
   observations unchanged.

The proofs adapt Krishnaswami’s segment, synchronization and truncation
arguments. The fifth-clause proofs, necessity theorems and clients are
Silmaril extensions. They leave the released orders intact. P9(b) and
arbitrary additional tests are outside their scope. For the separate
question of scheduler blocking, see [P5 and P6](closed-outcomes.md).

## Why I0 matters

In the [sharpness API][sharp], suppose `a` is persistent and
`M.step a h = some ∅`. Consider Krishnaswami’s pair
`(a; ret x) ⊕ ret x` and `ret x`. Persistence transports the lack
of outcomes to every fitting frame. The right branch supplies the
matching return. With known supports, `blocked_agree` and
`blocked_teq` give frame agreement and typed equality even with
the exact post `{(x, (h, emp))}`. Yet the left branch reaches a
stuck state beside the idle observer. `blocked_endpoints` and
`blocked_not_le` rule out even forward refinement.

`i0_iff_teq` and `i0_iff_agreeNom` quantify over all inputs at a
fixed nonempty result type in a machine with `M.Sched` and persistent
actions. The latter uses only the empty stop post. Necessity is for
the universal bridges. A particular pair can agree without I0.

The [clients][examples] test both sides of this distinction.

- `standard_I0` discharges I0 for the **typed** standard machine
  `(Std.modelD16 A).Mt`, including its allowed ghost actions.
  `standard_equiv` specializes P7. `rival_endpoints` inserts a flip
  with identical branches before a [two-lock region](open-lock.md).
  The observer holds the second lock and can acquire the first. Stuck
  is possible at its new state and impossible at its initial state.
- [`BlockedRead.machine`][model] changes only reads in the untyped heap
  machine. It is equivariant, invents no names and has local actions.
  `BlockedRead.separation` instantiates both failed implications with a
  read of an owned cell and a return of zero.

These examples concern SC. The assumptions on ghost observations for
[atomic safety](mixed-safety.md) belong to a different machine.

## Run the examples

From the repository root with the pinned toolchain, run

```sh
make check CHECK_TARGETS='+Silmaril.SSA.Refinement.TypedEndpoints.Examples.Thms'
lake env leanchecker --fresh Silmaril.SSA.Refinement.TypedEndpoints.Examples.Thms
```

Save the following as `Client.lean` and run
`lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean`.
The printed axiom sets contain only `propext`, `Classical.choice` and
`Quot.sound`.

```lean
module
import Silmaril.SSA.Refinement.TypedEndpoints.Examples.Thms

open SSA SSA.Refinement SSA.Refinement.TypedEndpoints
open SSA.Std SSA.Ref SSA.Nom OpenLock.Standard

-- The rival can be stuck after changing state, but never in its initial state.
example :
    let R := emptyInv ℕ
    let D := insert 0 ({1, 2} ∪ supp R)
    let c := (CTm9BA.choice backward backward).den (locks (1 : ℕ) 2)
    let E := OpenLock.rival (Heap ℕ) PUnit 1 2 R
    let σ := OpenLock.startCfg (Heap ℕ) {1, 2} {2} R 0 c
    Pool.StuckAt (modelD16 ℕ).Mt (thrD16 ℕ).sem E D σ ⟨false⟩ ⟨true⟩ ∧
      ¬ Pool.StuckAt (modelD16 ℕ).Mt (thrD16 ℕ).sem E D σ ⟨false⟩ ⟨false⟩ :=
  rival_endpoints 1 2 0 (by decide)

open Pool.LocalOutcomes.Examples (sem peer)
open BlockedRead (machine names choice zero)

example : machine.AgreeNom names choice (Tree.ret zero) peer.1 ∧
    ¬ NoFault.LeS machine sem (fun _ => ∅) names
      (Tree.thrF choice) (Tree.thrF (Tree.ret zero)) peer :=
  ⟨BlockedRead.separation.1, BlockedRead.separation.2.2⟩

#print axioms SSA.Refinement.TypedEndpoints.equiv_of_teq
#print axioms SSA.Refinement.TypedEndpoints.equiv_of_agreeNom
#print axioms SSA.Refinement.TypedEndpoints.i0_iff_teq
#print axioms SSA.Refinement.TypedEndpoints.i0_iff_agreeNom
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[p7]: ../../../../Silmaril/SSA/KrishnaswamiDec16/Thread/PoolSloppyInf/Thms.lean
[p9]: ../../../../Silmaril/SSA/KrishnaswamiRevised/Thread/PoolBridgeCut/Thms.lean
[stuck]: ../../../../Silmaril/SSA/KrishnaswamiBridge/Thread/PoolStuck/Defs.lean
[main]: ../../../../Silmaril/SSA/Refinement/TypedEndpoints/Thms.lean
[replay]: ../../../../Silmaril/Proofs/SSA/Refinement/TypedEndpoints/Replay.lean
[finite]: ../../../../Silmaril/Proofs/SSA/Refinement/TypedEndpoints/Finite.lean
[sharp]: ../../../../Silmaril/SSA/Refinement/TypedEndpoints/Sharpness/Thms.lean
[examples]: ../../../../Silmaril/SSA/Refinement/TypedEndpoints/Examples/Thms.lean
[model]: ../../../../Silmaril/SSA/Refinement/TypedEndpoints/Examples/Defs.lean
