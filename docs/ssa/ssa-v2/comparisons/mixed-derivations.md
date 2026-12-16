# From guarded SSA derivations to an atomic RA pool

**Neel Krishnaswami** designed the concurrent calculus, protocol rules,
ghost machine and worlds in *ssa-v2*. See the [notice][notice] and the
[guarded release][release] at `899e2461a94d6d3108c5cbcc73d59fafacb5d69e`.
The observation policy first appeared at `2920f0f3eb2c1874a37c06ca02597b38f0f5f505`.
The adequacy proof, read-only criterion and typed example below are Silmaril
extensions. They address `notes/concurrent/ra/cas.md` §8.2, especially
items 4 and 9, and `notes/concurrent/ra/plan.md`, decision 68.

**A region or label typing gives partial safety of its actual denotation.**
With compatible instructions and observations, every typing rule except
read-only invariant strengthening works without any effect semantics.
There is an exact additional test for allowing that rule. A fitting initial
decomposition then gives fault freedom and a return post for every physical
pool exit. This supplies the derivation premise left open in
[MixedSafety](mixed-safety.md#failure-and-limits).

## Proof index

Import `Silmaril.SSA.MixedDerivations.Thms` for the general result. Names
below are in `Silmaril.SSA.MixedDerivations`. Source paths in the table
are relative to `lean/SSA`.

| Krishnaswami's interface | New result and premises |
| --- | --- |
| `Generic/Calculus/Ref/Model`, `Generic/Calculus/Conc/Rules` | `observe` and `congObserve` ask for functionality and `Interpretation.Observable` wherever the framed precondition is inhabited. [`observe`][observe] proves the safety field when licensed functional families preserve replies after cell erasure. [`observations_of_noCell`][stage] suffices. The default policy `True` alone is unsafe. |
| `RA/Atomic/Rules`, `Generic/Calculus/Conc/Safety` | [`Compatible`, `safety`][compat] require bijective replies, equivariant protocol application, the observation policy above and [`Fits`][fits] for each instruction. [`opAt`][instr] derives the framed continuation rule. With an injective action map, `instruction_iff` reduces the isolated test to protocol safety without ghost steps. |
| `Generic/Calculus/Conc/SafetyModes` | [`split`, `arrive`][parts], [`held_loop`][control], [fork and join][threads] and [lock transfer][locks] lift ownership through control flow and publishing views. Both typing modes use the same partial relation. |
| `Generic/Calculus/Conc/MetaRules`, `SC/Conc/Sound` | [`typing_iff`, `typing_all_iff`][typing] characterize safety of all region and label typings for any supplied moded safety interface. [`region_valid`, `label_valid`][main] instantiate it on the mixed stage. These use Krishnaswami's rule lemmas directly. His `CDerOn.soundIn` also treats effects and equalities and has additional premises. |
| `RA/Atomic/GhostWorld`, `RA/Atomic/GhostStage` | [`region_good`, `label_good`][main] initialize a world. [`Starts.not_faults`, `Starts.exits`][world] apply to the relabelled pool. At the standard sorts [`pool_eq`, `parts_eq`, `safe_eq`, `good_eq`][stage] identify the machines, safety and world with `machW`, `machWC`, `ASafeW`, `AGoodW`. |

## What the hypotheses mean

* The physical pool stores histories. Ghost reads see the last-value heap
  with an empty cell map. Assertions see the last values **and** protocol
  cells and thread tokens. `NoCell` preserves family membership at the
  same reply after dropping cells. The surrounding frame may own cells.
* [`Current`][current] bounds the last timestamp and publishing view of
  every owned history and the first timestamp of every owned protocol share.
  This is also Krishnaswami's `CurC` condition in `RA/Atomic/StageErase`
  at `a518e050d77a4f8e9add899941b89fa6141891b0`.
* `Fits` tests each admissible argument, ghost parameter and known input
  holding at an isolated instruction. Every return must satisfy its post and
  be current. A fresh specification must avoid all incoming known names.
  The test needs no typed continuation. It does not require a return.
* [`Initial`][initial] joins the held part, invariant reserve and frame.
  The whole has no outstanding handles or locks. The known names cover the
  whole, held part, view, environment and any label argument. The projected
  part and obligation token meet the entry assertion. Pool initialization
  needs an inhabited type of thread formulas.
* Each exit has a representative of the same nominal result with a current
  holding in the typed post. Private names may change. The known set can
  grow and the obligation set can change at the original level. This result
  establishes neither termination, fairness, effect soundness nor equality
  with an SC run. It does not erase ghost-dependent control flow.

## Why the read-only test is exact

[`ReadOrbit`][orbit] tests a derivable read-only region on known inputs
satisfying its precondition. If it is safe, it must remain safe when its
post also requires a permutation of the input logical holding, including
the obligation token. The permutation must fix the environment as a value.
This orbit is the smallest equivariant assertion containing the input.
It implies every asserted invariant there. Conversely, apply `roInv` to
the orbit itself with an empty frame. Thus the test is necessary and
sufficient for **universal typed tree safety** with `roInv` enabled.
[`ReadBack.orbit`][typing] permits the stronger test of literal equality.

For `CDerOn`, supply `R false .roInv → ReadOrbit …` to the adequacy
theorems. For `CDer`, use `hd.toOn` with the unrestricted test.
Effect conversion retains a premise typing the same term. It needs no
equality semantics for this safety conclusion. With `roInv` enabled the
test covers converted read-only grades too.

## A returning program and a counterexample

[`Allocation.derived`][program] allocates an atomic location with an
empty reserve at each value, frames its full token around an observation
of the initial heap entry, then jumps to the return label with the new
name. [`alloc_fits`][alloc] uses Krishnaswami's `ATriple.allocAt`.
Unused instructions have empty preconditions. [`good`][program] works
for every initial address and value. [`exits`][run] constructs two pool
steps and a return with timestamp one, avoiding any finite set of names.

[`read_only_counterexample`][negative] instead assigns a read-only grade
to allocation in an admissible syntactic algebra. The full `CDer` rules
then derive a typing requiring a full protocol share and an empty cell
map on the same part. `invalid_strengthening` rules it out using the
successful run, even modulo renaming. This refutes omitting effect
compatibility. Krishnaswami's soundness theorem assumes it.

```lean
import Silmaril.SSA.MixedDerivations.Examples

open SSA SSA.RAV Silmaril.SSA.MixedDerivations
open Silmaril.SSA.MixedDerivations.Allocation
open scoped ProdAlg

example (d : ℕ) (v : Val ℕ) :
    ¬ RPoolFaults (Atomic.machW ℕ Unit)
      (start threads actions replies (program.den (inputs d v)), Views.init (view d v))
      (owned d v).1.1 := (good d v).not_faults

#check Allocation.atomic_world
#check Allocation.exits
#print axioms typing_all_iff
#print axioms region_good
#print axioms Allocation.read_only_counterexample
```

Build the [client][example] and replay the new modules on their imports.

```sh
make check CHECK_TARGETS=+Silmaril.SSA.MixedDerivations.Examples
find Silmaril/SSA/MixedDerivations Silmaril/Proofs/SSA/MixedDerivations -name '*.lean' |
  sed 's,\.lean$,,;s,/,.,g' |
  lake env xargs -n1 sh -c 'SILMARIL_REPLAY_MODULE="$1" lean tools/compiler-explorer/Replay.lean' _
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[release]: ../krishnaswami-guarded.md
[main]: ../../../../Silmaril/SSA/MixedDerivations/Thms.lean
[observe]: ../../../../Silmaril/SSA/MixedDerivations/Observe/Thms.lean
[stage]: ../../../../Silmaril/SSA/MixedDerivations/Stage/Thms.lean
[compat]: ../../../../Silmaril/SSA/MixedDerivations/Defs.lean
[fits]: ../../../../Silmaril/SSA/MixedDerivations/Instruction/Defs.lean
[instr]: ../../../../Silmaril/SSA/MixedDerivations/Instruction/Thms.lean
[control]: ../../../../Silmaril/SSA/MixedDerivations/Control/Thms.lean
[threads]: ../../../../Silmaril/SSA/MixedDerivations/Transfer/Thms.lean
[locks]: ../../../../Silmaril/SSA/MixedDerivations/Locks/Thms.lean
[parts]: ../../../../Silmaril/SSA/MixedDerivations/Parts/Thms.lean
[current]: ../../../../Silmaril/SSA/MixedDerivations/Current/Defs.lean
[typing]: ../../../../Silmaril/SSA/MixedDerivations/Typing/Thms.lean
[orbit]: ../../../../Silmaril/SSA/MixedDerivations/Typing/Defs.lean
[initial]: ../../../../Silmaril/SSA/MixedDerivations/World/Defs.lean
[world]: ../../../../Silmaril/SSA/MixedDerivations/World/Thms.lean
[program]: ../../../../Silmaril/SSA/MixedDerivations/Program/Thms.lean
[alloc]: ../../../../Silmaril/SSA/MixedDerivations/Allocation/Thms.lean
[run]: ../../../../Silmaril/SSA/MixedDerivations/Run/Thms.lean
[negative]: ../../../../Silmaril/SSA/MixedDerivations/ReadOnly/Thms.lean
[example]: ../../../../Silmaril/SSA/MixedDerivations/Examples.lean
