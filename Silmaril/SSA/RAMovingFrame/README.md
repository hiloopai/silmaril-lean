# Moving frames and loops in Neel Krishnaswami’s *ssa-v2*

This extension of §§9.5–9.6 uses the machine, separation algebra, nominal
outcomes and loops of **Neel Krishnaswami**, *ssa-v2*,
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [attribution and notices](../../../NOTICES/KrishnaswamiSSA).
The theorems here are new one-way results. The fixed-frame proof adapts
Krishnaswami’s proof of agreement in `Run.IterAgree`. The moving-frame
proofs use his existing `Par.RelNom` and `Par.RelNomIter` rules.

Import `Silmaril.SSA.RAMovingFrame.Thms`. Names below are in
`Silmaril.SSA.RAMovingFrame`. Build with
`lake build --wfail +Silmaril.SSA.RAMovingFrame.Thms`.

## Exact observations (§9.5c, d, g)

The left tree implements the right. An exit observes the returned value
**and the entire store**, modulo private names. Refinement also preserves
may-divergence. A fault of the specification is top in the fixed-frame order.
The moving orders also compare frame states reached, divergence at a
particular frame state and runs with infinitely many marked environment moves.

* `along_nominal` restricts `RefAlong` to named environments. For supported
  trees with an implementation that cannot fault on its own part,
  `nominal_refines` and `along_refines` give `Refines` in **every**
  compatible fixed frame. A frozen environment carries that frame. The
  proof chooses private names away from its support and restores the frame
  before comparing nominal outcomes. The specification need not be safe.
* `project_exit` erases moves from a nonfaulting RA thread’s run and keeps
  its exact exit representative. This uses locality of the ordinary machine.
* `nominal_bind` and `nominal_dagger` preserve `RefNom`. Continuations
  need only refine at unframed exits. The loop invariant is an arbitrary
  predicate on the loop input and the owned store. Each implementation
  round must be safe and restore the invariant on **every representative**
  of each unframed back edge. The name bound grows with the input, part
  and fresh names. These rules include infinite and silent rounds.
* `refines_dagger` proves fixed-frame monotonicity from a specification
  body triple and one-way body refinement under the invariant. It works
  for any equivariant machine satisfying `NoInvent`, in particular
  `raW` by `raW_equivariant` and `raW_noInvent`. It uses finite supports
  of the bodies and postconditions. The specification triple excludes the
  fault-top case and supplies the back-edge invariant.
* `Machine.Refines.triple` already transports partial triples.
  `refines_total` transports total triples for `raW`, where no action blocks.

The nominal composition rules quantify over equivariant, name-bounded
environments. They do not prove composition for arbitrary `RefAlong`
environments. The frame may change between steps. It must still join with
the owned part in the well-formed separation algebra. These rules do not
license writes to shared histories, transfer through a lock, or changes to
the exact observed message log.
