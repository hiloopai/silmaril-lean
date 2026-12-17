# Strong SC, atomic RA and SC♭ for the mixed pool

**Neel Krishnaswami** designed the machines and the comparison in *ssa-v2*,
`notes/concurrent/ra/cas.md` §§1.3–2.5, revision
`e12336bd2bf1086fc0c25a4b0fdf748215ba19a5`. See the [notice][notice] for
the original pin `80df7eaef18731316a51ccf036a32b6eb662b033`, permission
and third-party credits. Silmaril adds the two view-free machines, the
pool proofs, the exact CAS criterion, and the applications below. The
RA steps, chain preservation, scheduler and world invariant are
Krishnaswami's released definitions and theorems.

**On consecutive histories, with no fault on any RA schedule, the
successful behaviors satisfy SC ⊆ RA ⊆ SC♭.** Compare last values on
the left and entire value lists on the right. Both inclusions can be
strict. This holds for the atomic signature and for the same signature
with physical ghost observations.

## What the bounds preserve

| Claim | Public API in `Silmaril.SSA.MixedSCBounds` | Premises and observations |
| --- | --- | --- |
| §2.1 [strong SC][strong] and [SC♭][flat] | `strong`, `flat`, `lastHeap_logs` | Strong CAS compares with the last value. SC♭ can also fail with any differing recorded value. Successful updates append, ordinary writes and unshare reset, free removes. Lists run newest first, retaining duplicates. |
| §2.2 S1 [actions][lower] and [pools][below] | `strong_below`, `sc_below`, `Below.step`, `.reaches`, `.exits`, `.not_faults`, `.diverges`, `.deadlocks` | No chain assumption. Lift from a nonfaulting RA input. Literal steps require freshness for the extra RA support. For runs, exclude all reachable RA faults. Endpoints allow simultaneous permutation, exits preserve the nominal result and heap together. |
| §2.2 S2 [actions][upper] and [pools][bounds] | `flat_project`, `flat_fault`, `atomic_projection`, `mixed_projection`, [`Projection`][projection] | Consecutive messages force a successful update to read the last one. The chain persists. Every successful RA step, reachable endpoint and exit projects with identical scheduler and names. Divergence and deadlock project too. No global safety premise. |
| §§2.3–2.5 [separations][examples] | `make_pair`, `strict_lower`, `strict_upper`, `hidden_race` | Atomic allocation of 0 and a successful update to 1 produce the input history. The singleton pools return the reply of CAS expecting 1. At the old view RA can return failure with 0. At the writer's view only SC♭ can do so. Both RA probes are fault-free. |

The two input views model an observer and the writer. The probes start
**after** the two machine actions. They need no protocol typing. An
ordinary read at the old view faults in RA while both view-free pools
are safe. Thus SC♭ safety alone cannot prove race freedom. A projected
successful run also says nothing about faults on *additional* SC♭ runs.
The bounds use individual pool predicates, without identifying the two
fault-sensitive outcome functions. Deadlock is reachable stuckness.
Divergence permits a bottom thread or an infinite sequence of steps,
with no fairness restriction.

## When strong SC is exact

- [`cas_agrees_iff`][agreement] characterizes a live nonfaulting CAS on a
  chain. Every readable message whose value differs from the expectation
  must have the last value (`LastMismatch`). It is enough to have seen the
  last timestamp. [`covered_cas`][agreement] then works even with gaps.
- [`handoff`][handoff] schedules two distinct threads at release and
  acquire of a held lock. If the releaser covers the latest timestamp
  of a cell, the acquirer's view permits an ordinary read and exactly
  the strong CAS replies and erased heaps. This is an immediate handoff.
  An intervening update needs a new visibility argument.
- [`out_eq` and `deadlocks_iff`][refinement] require an initial chain,
  absence of reachable RA faults and `Matches` at reachable machine
  nodes. Only CAS contributes a condition to `Matches`. These premises
  suffice for equality of the erased `outR` and scheduler `out`
  (nominal exits and divergence), and separately of possible deadlock.
  Necessity is local to the CAS reply. A continuation may discard it.
- [**Whole ownership at CAS**](mixed-whole-cas.md) gives a typing rule
  that derives agreement at every reachable CAS and excludes faults.
  Shares can split across a fork and recombine at join. Only the
  histories used by atomic operations need to be consecutive, and
  the protocol invariant supplies this fact. The typed theorem
  permits gaps in the input and frame.

## From the stage to physical memory

For the framed RA and strong SC triples of typed regions and labels,
see [atomic stage adequacy](atomic-stage-adequacy.md).

[`stage_safe_iff` and `stage_valid`][stage] accept
`SSA.Designated.RAV.Atomic.aPart` on the original tree. In the
[operation specification system][ops] the conclusion of `OpXAt` is
`ValidAt`, after discharging the annotation, exchange and continuation
premises. The bridge starts there, independent of the specification
family. It requires a precondition holding, sufficient known names,
a nonempty formula type and [`Initial`][initial]. The latter supplies
currency, support, the invariant reserve, a compatible frame and
initially empty handles and locks. `Atomic.interp` requires `NoCell`
for observation. All three physical machines observe the last heap
with empty protocol cells. Assertions retain the cells.

[`world_ra_post` and `world_sc_post`][world] locate the postcondition
holding **inside the whole that produced the physical final memory**.
Its complement still contains the original frame. Private names may
change together in the representative. For [designated derivations][designated],
apply `sc_not_faults`, `ra_post` or `sc_post` to `region_good` or
`label_good`. This needs no extra chain, CAS or read-only check. Any
premise used to obtain validity, including a read-only invariant law
when that rule is enabled, remains upstream of this bridge. No general
soundness of arbitrary exchange contracts or of SC♭ triples is assumed.

## Reproduce

```sh
make check CHECK_TARGETS="+Silmaril.SSA.MixedSCBounds.Examples.Thms +Silmaril.SSA.MixedSCBounds.Handoff.Thms +Silmaril.SSA.MixedSCBounds.Stage.Thms +Silmaril.SSA.MixedDesignations.Allocation.Thms"
lake env lean -DwarningAsError=true Client.lean
```

Save the following as `Client.lean`. The first example uses a returning
allocation and ghost observation derived without the read-only rule.
The second discharges all three equality premises for the writer.

```lean
import Silmaril.SSA.MixedSCBounds.Examples.Thms
import Silmaril.SSA.MixedSCBounds.Handoff.Thms
import Silmaril.SSA.MixedSCBounds.Stage.Thms
import Silmaril.SSA.MixedDesignations.Allocation.Thms

open SSA SSA.RAV Silmaril.SSA.MixedSCBounds
open Silmaril.SSA.MixedDesignations (packThreads)
open Silmaril.SSA.MixedDesignations.Allocation (program threads good)
open Silmaril.SSA.MixedDerivations.Allocation (actions replies inputs owned)
open scoped ProdAlg

example (d : ℕ) (v : Val ℕ) :
    ¬ (sc ℕ Unit (SSA.Ref.TyDen (Std.base ℕ))).PoolFaults
      (Silmaril.SSA.MixedDerivations.start (packThreads threads) actions replies
        (program.den (inputs d v))) (erase (owned d v).1.1) :=
  sc_not_faults (good d v)

local notation "El" => SSA.Ref.TyDen (Std.base ℕ)

example (l : ℕ) :
    let s := testCAS l Unit El
    (outR (Atomic.machW ℕ Unit) (s, Views.init (writer l)) (updated l)).map
      (fun O => Option.map (over ℕ).eraseRun '' O) =
      (sc ℕ Unit El).withSched.out (run s) (erase (updated l)) :=
  out_eq (strict_upper l Unit El).1 (make_pair l).2.2 (writer_matches l Unit El)

#print axioms mixed_projection
#print axioms handoff
#print axioms stage_valid
#print axioms world_sc_post
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[strong]: ../../../../Silmaril/SSA/MixedSCBounds/Strong/Defs.lean
[flat]: ../../../../Silmaril/SSA/MixedSCBounds/Upper/Defs.lean
[lower]: ../../../../Silmaril/SSA/MixedSCBounds/Lower/Thms.lean
[below]: ../../../../Silmaril/SSA/MixedSCBounds/Pool/Thms.lean
[upper]: ../../../../Silmaril/SSA/MixedSCBounds/Upper/Thms.lean
[bounds]: ../../../../Silmaril/SSA/MixedSCBounds/Bounds/Thms.lean
[projection]: ../../../../Silmaril/SSA/MixedSCBounds/Projection/Thms.lean
[examples]: ../../../../Silmaril/SSA/MixedSCBounds/Examples/Thms.lean
[agreement]: ../../../../Silmaril/SSA/MixedSCBounds/Agreement/Thms.lean
[refinement]: ../../../../Silmaril/SSA/MixedSCBounds/Refinement/Thms.lean
[handoff]: ../../../../Silmaril/SSA/MixedSCBounds/Handoff/Thms.lean
[stage]: ../../../../Silmaril/SSA/MixedSCBounds/Stage/Thms.lean
[initial]: ../../../../Silmaril/SSA/MixedDerivations/World/Defs.lean
[world]: ../../../../Silmaril/SSA/MixedSCBounds/World/Thms.lean
[ops]: https://github.com/hiloopai/silmaril-lean/blob/59d77f8b82903c3ba463cecd66fe9d34dd79bd6e/docs/ssa/ssa-v2/krishnaswami-op-specs.md
[designated]: mixed-designations.md
