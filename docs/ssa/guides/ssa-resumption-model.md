# Neel Krishnaswami’s SSA trees and resumptions

[Neel Krishnaswami wrote the original development and notes](../../../NOTICES/KrishnaswamiSSA/README.md).
The source is *ssa-v2* at `80df7eaef18731316a51ccf036a32b6eb662b033`.
This topic adds new Silmaril proofs to (M1) and (G4). All the trees, runs, name
restrictions, segment operations and thread quotients come from the pinned port.

**Result.** On sets, the original trees freely interpret action instances in
complete Elgot monads. With names, the thread quotient embeds as the image of
the trees in a bounded final system. For one named environment there is also
a final system whose transitions are actual wait-fixed segments. The bound on
successful ends must accommodate waiting to obtain a segment submonad.

## Reading and checking the API

Import [`Silmaril.SSA.ResumptionModel.Thms`](../../../Silmaril/SSA/ResumptionModel/Thms.lean).
New names below are in `Silmaril.SSA.ResumptionModel`. Original names start
with `SSA`. Each linked header gives the precise parameters.

```sh
lake build --wfail +Silmaril.SSA.ResumptionModel.Thms
lake env leanchecker --fresh Silmaril.SSA.ResumptionModel.Thms
make check-source
```

## M1 on sets

See `notes/lab-assertions-theory.md` §§2.2–2.4, `notes/concurrent/theorems.md`
and `proofs-machine.md` (M1), and `lean/SSA/Tree/{Basic,Dagger,DaggerUnique}.lean`.
Krishnaswami proves the tree laws and cites
[Goncharov, Rauch, Schröder and Jakob, *Unguarded Recursion on Coinductive Resumptions*](https://arxiv.org/abs/1405.0854v4).
The new connection uses Silmaril’s [CALCO 2019 development](../../projects/logic/calco2019.md)
of Levy and Goncharov, in particular initiality of Maybe and
`Silmaril.Calco2019.Maybe.resumption_freeOn`.

* [`terminal`, `trees`, `unit_eq`, `extend_eq`, `suspension_eq`, `freeOn`](../../../Silmaril/SSA/ResumptionModel/Trees/Thms.lean).
  For response family `R`, the functor sends `Y` to
  `(X ⊕ (Σ a, R a → Y)) ⊕ 1`. Observing the root makes `SSA.Tree R X`
  terminal. Corecursion uses the tree dagger guarded by action nodes.
* [`bind_eq`, `dagger_eq`, `preserves_strength`, `freeInstances`](../../../Silmaril/SSA/ResumptionModel/Free/Thms.lean).
  Given a complete Elgot monad `S` on types and one element of `S (R a)`
  for each action `a`, exactly one iteration-preserving monad morphism
  sends `node a ret` to that element. Naturality preserves the canonical
  strength. To identify the two iterations, the proof checks the fixpoint
  equation and uses finite-run induction in Maybe to rule out a successful
  result on an infinite chain of immediate recursive returns.

## G4 with names

See `notes/concurrent/model.md` §§5.8–5.9, `theorems.md` and `proofs-monad.md`
(G4), and `lean/SSA/{Seg/Res,Thread/Bisim,Thread/Cut}.lean`.
Krishnaswami defines `Machine.res` by quotient, proves its monad laws and
lifting property, and gives `bisim_iff_segFam_cutCls`. The notes distinguish
this construction from the proposed greatest fixed point. The following
comparison, finality proofs and qualifications are new.

### The quotient and its image

The comparison assumes an equivariant machine, `NoInvent` and `NomSepAlg.W1`.
It ranges over all fitting positions in named environments. The domain is
the original finitely supported threads, without a typing or safety premise.

| Header | Result |
| --- | --- |
| [Heads](../../../Silmaril/SSA/ResumptionModel/Heads/Thms.lean) | `project` reads an exit or a thread kind, argument and all continuations. The total reader defaults to stop on malformed right summands. `AExits.cut_end` and `Tree.fs_sub_of_fs` ensure that this fallback never affects a reachable end. |
| [Segments](../../../Silmaril/SSA/ResumptionModel/Segments/Thms.lean) | `segment_map` and `segFam_map` transport results under the binder. They preserve both marks, dead ends and the infinity flag. |
| [Comparison](../../../Silmaril/SSA/ResumptionModel/Comparison/Thms.lean) | `out_quotient` is the coalgebra square for `Machine.toRes`. `out_injective` is joint over all tests. `bisim_of_kernel` reflects stable equivariant identifications into first-segment bisimulation. |
| [Image](../../../Silmaril/SSA/ResumptionModel/Image/Thms.lean) | `exists_separating` selects a small family for each machine, annotation type and result type. `exists_image` embeds the quotient into a final system for those tests. The range equals the tree denotations and equality there is exactly `Machine.Bisim`. |

All tests together live one universe higher. A distinguishing test can be
chosen for each pair of trees and each kernel on their heads. Equivariance
makes equality under name restriction monotone in the kernel. This gives
separation even after mapping the continuations. The ambient system here
allows arbitrary bounded observations at the selected tests. The proof
does not postulate a single environment realizing all tests.

### Finality and bounds for a fixed environment

[`segment_final`](../../../Silmaril/SSA/ResumptionModel/Fixed/Thms.lean)
uses the actual `Seg.segN` carrier, fixed by waiting on both sides.
For any index type `K` in the same universe, the final transition and every
input transition have at most `|K|` successful marked ends **per position**.
They commute with permutations fixing the environment names. Morphisms are
equivariant under all finite permutations and commute via the segment bind
and return. For empty environment names this imposes full equivariance on the
transitions too. [`tree_denotation`](../../../Silmaril/SSA/ResumptionModel/Machine/Thms.lean)
applies this result to the full first segment of each original thread.
A single environment need not distinguish the classes of `Machine.res`.

The common [finality proof](../../../Silmaril/SSA/ResumptionModel/Final/Thms.lean)
codes a pointed system by finite paths of permutations and responses, with
representatives of the restricted exits at each vertex. Equality of codes
gives a stable identification. Taking the quotient of all pointed systems
by stable identifications yields a small nominal carrier. The code uses
classical choice and need not itself be equivariant.

* [`bounded_segFam`, `bounded_out`](../../../Silmaril/SSA/ResumptionModel/Bound/Thms.lean)
  use a mark, bound names, a finite action-response path and the final position.
  The bound is independent of the result type. `countable_treeTransition`
  suffices when names, the path alphabet, resources and supported environment
  states are countable.
* [`waitBound_iff_ret`, `within_bind`, `within_dagger`](../../../Silmaril/SSA/ResumptionModel/Closure/Thms.lean)
  characterize closure for infinite bounds. Waiting must fit the bound.
  Sequencing uses pairs of indices. Successful loop exits use finite lists.
  [`submonad`, `inclusion_range`](../../../Silmaril/SSA/ResumptionModel/Monads/Thms.lean)
  give the resulting complete Elgot submonad and its exact image.
* `no_uniform_wait_bound` constructs, for each candidate `K`, a named
  environment with empty frames and discrete states indexed by subsets of
  `K`. A single move can reach every state. Thus the per-position bound cannot
  depend on the machine alone when the environment ranges over the port’s
  entire type of environments.
* [`powerset_segments`, `no_unbounded_final`](../../../Silmaril/SSA/ResumptionModel/Obstruction/Thms.lean)
  prove the unrestricted obstruction for a nonempty position space and a
  permutation-fixed fork annotation. Arbitrary subsets of fixed results
  survive waiting. Adding a root for each subset forces an injection of the
  powerset of fixed states into the fixed states of a purported final system.
* [`unrealizable`](../../../Silmaril/SSA/ResumptionModel/Realizable/Thms.lean)
  exhibits an invariant wait-fixed segment with zero exits and the infinity
  flag set. At a fitting test without marked moves no tree class can show it.

The bound concerns successful ends only. Dead observations already range over
a fixed type. These results establish coalgebra finality and the segment
submonad separately. They do not construct a nominal resumption coproduct
or identify the single-environment carrier with the all-tests quotient.
Pool observations and the typed pool bridge are separate developments.
