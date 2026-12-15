# Neel Krishnaswami's λ_iter and Sail byte memory

Neel Krishnaswami wrote the intrinsically typed source syntax and its
metatheory in *ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [source notice](../../../../NOTICES/KrishnaswamiSSA/README.md).
The signature adapter, memory interpretation and proofs in this lesson
are new. They use the existing [compiler correspondence](../../../Calculi/SSABridge/Regions/Thms.lean)
and [Sail memory scheduling proof](../../../Machine/MemInterface/V2/Sail/BlockBridge/README.md).

## Follow the argument

1. [EffectSignature](../../../Calculi/EffectSignature/Thms.lean) places every
   native opcode in the effectful part of a source signature. Its
   `represents` theorem uses `SSABridge.region_representable` on the
   relabelled single-exit region. `term` then proves finite evaluation
   equivalence through `SSABridge.toRegion_eval_iff` and
   `Region.Eval.mapInstr_iff`. One source term works for all instruction
   relations, inputs and machine states.
2. [The lesson](Thms.lean) specializes this theorem to Sail.
   `block` starts with the actual typed lowering. `threads` represents
   each thread independently of the event word. Combine it with
   `BlockBridge.schedule_iff`, `sc_iff` or `tso_iff` for handler runs.
3. `sbCode` is a concrete term of Krishnaswami's calculus.
   `sb_replay` checks its interpretation against the native block
   directly. `store_buffering` runs that same term in two environments
   and separates SC from drained TSO using just the returned bytes.

The general representation is existential. Its semantics uses Silmaril's
LetIter evaluator through the existing compiler. Threads interleave at
successful V2 requests. The example uses ordinary one-byte reads and
writes, empty initial and final FIFOs and no lock or fence. See the
scheduling proof for the wider block contract. This interpretation makes
no claim about arbitrary source equations, primitive commutation, the
source concurrent pool or equivalence with another RA machine.

This leaf keeps the Machine and Calculi regions independent. Build it with

```sh
lake build --wfail +Silmaril.Courses.ConcurrentSSA.Sail.Thms
```
