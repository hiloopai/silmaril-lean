# Neel Krishnaswami’s message-passing proof and SSA layers

**Neel Krishnaswami** wrote *ssa-v2* and the proofs at
`a2ebf544f396e3308a97fe978015623e04822480` (16 December 2026).
Silmaril publishes them with his permission. The [notice](../../../NOTICES/KrishnaswamiSSA/README.md)
records the original pin `80df7eaef18731316a51ccf036a32b6eb662b033` and third-party credits.

The [next release](krishnaswami-bridge.md) adds structured signatures, thread safety transport
and a CAS counter with an owned cell. The message API below remains available.

A parent reads a shared data cell **before joining the child that wrote it**.
Neel’s proof shows that the program cannot fault and that **any exit returns 37**.
The [earlier CAS release](krishnaswami-cas-use.md) supplied the message
family. This addendum supplies the two-thread program and proofs.

- [Use the pool result](#use-the-pool-result)
- [Follow the resource transfer](#follow-the-resource-transfer)
- [Choose a layer import](#choose-a-layer-import)
- [Revision tables and checks](#revision-tables-and-checks)

## Use the pool result

The [concrete header](../../../Silmaril/SSA/KrishnaswamiMessage/RA/Atomic/InstMsg/Thms.lean)
suffices for both results. `msgPass_not_faults` excludes faults in the
release/acquire pool after `Tree.forget`, from any initial memory and view.
`msgPass_exits` needs only an exit of that pool. Both work over any
infinite name type with decidable equality.

```lean
module

import Silmaril.SSA.KrishnaswamiMessage.RA.Atomic.InstMsg.Thms

open SSA RAV RAV.Atomic

example {m m' : Mem ℕ} {V V' : RA.View ℕ} {N : Finset ℕ} {r : Val ℕ}
    (h : RPoolExitsV (Atomic.mach ℕ)
      (St.init (Tree.forget (msgPass (CASUse.IFml ℕ) msgSem.pre msgSem.tok)), Views.init V)
      m N r V' m') : r = Val.num 37 :=
  msgPass_exits h
```

These are partial correctness results. They prove neither termination
nor fairness. The triple also identifies the program’s **owned part** at
return. `CASUse.closed_exits` gives that postcondition at a representative
of the nominal outcome. `CASUse.num_of_res` transfers the number to the
observed result. No equality of the entire final heap is asserted.

## Follow the resource transfer

The [program](../../../Silmaril/SSA/KrishnaswamiMessage/RA/Atomic/Msg/Defs.lean)
allocates a data cell `x` and atomic flag `y`, both initially 0.
The [abstract proofs](../../../Silmaril/SSA/KrishnaswamiMessage/RA/Atomic/Msg/Thms.lean)
live under `SSA.RAV.Atomic.MsgSem`. Source paths are relative to
`lean/SSA/RA/Atomic/`. See `notes/concurrent/ra/cas.md` §§7.4–7.5.

| Stage | What the triple establishes |
| --- | --- |
| Fork | `msgFork_triple` splits the token for `y`. The child receives half and the cell `x ↦ 0`. The parent keeps half and a join handle. |
| Send | `msgChild_thread` writes 37 at `x`. `send_triple` exchanges the flag for 1, transferring `x ↦ 37` into the shared family. The child leaves its half token for the join. |
| Receive | `recv_triple` retries CAS from 1 to 2. Failure preserves the token. Success yields the token and `x ↦ 37` at the receiving view. `msgTail_triple` reads the cell with the token and handle as a frame. |
| Join and cleanup | `msgJoin_triple` recovers the other half. `msgEnd_triple` unshares and frees the flag. `msgPass_triple` starts at the empty part and ends with result 37 and an owned cell containing 37. |

In `Msg.lean`, `MsgSem` requires nominal families and formulas, a
view-monotone interpretation, and a family for each `x` denoting
`x ↦ 37` at 1 and the empty part at every other value. The two fork
formulas are equivariant and must denote the child’s initial and final
resources in the table. Their precision and that of every family case
are **derived** by `pre_precise`, `tok_precise` and `fam_precise`.
The send and receive triples work with any token share in the precondition
and require `y` in the known-name set. The closed program supplies its
own names, token and split. In `InstMsg.lean`, `msgSem` meets all the
model hypotheses using the existing `CASUse.IFam` and `CASUse.IFml`.

- [Triple.lean](../../../Silmaril/SSA/KrishnaswamiMessage/RA/Atomic/Triple/Thms.lean)
  adds `vstar_right_comm` and `vstar_precise` for separating conjunction.
- [Flip.lean](../../../Silmaril/SSA/KrishnaswamiMessage/RA/Atomic/Flip/Thms.lean)
  adds `ptsTo_read` for an exact value beside a monotone frame.
- [Inst.lean](../../../Silmaril/SSA/KrishnaswamiMessage/RA/Atomic/Inst/Thms.lean)
  gives the shorter precision proof as `CASUse.isem_precise_star_via_vstar`.
  The earlier proof and statement remain available as `CASUse.isem_precise_star`.

## Choose a layer import

[`Silmaril.SSA.KrishnaswamiMessage.Thms`](../../../Silmaril/SSA/KrishnaswamiMessage/Thms.lean)
includes the four layers and all earlier umbrellas. For a smaller import,
append a suffix from the table to `Silmaril.SSA.KrishnaswamiMessage.`.
Each layer exposes all the headers in its source import closure.

| Suffix | Subject | Own leaf modules | Required leaves including dependencies | Additional leaf headers visible |
| --- | --- | ---: | ---: | ---: |
| [`Generic.Thms`](../../../Silmaril/SSA/KrishnaswamiMessage/Generic/Thms.lean) | Syntax, categorical semantics, machines and abstract judgments | 355 | 355 | 61 |
| [`Models.Thms`](../../../Silmaril/SSA/KrishnaswamiMessage/Models/Thms.lean) | Concrete sequential models | 6 | 25 | 47 |
| [`SC.Thms`](../../../Silmaril/SSA/KrishnaswamiMessage/SC/Thms.lean) | Sequential consistency | 246 | 457 | 15 |
| [`RA.Thms`](../../../Silmaril/SSA/KrishnaswamiMessage/RA/Thms.lean) | Release/acquire, including message passing | 81 | 455 | 4 |

The source layer imports enforce exclusions. **Silmaril’s layer imports
preserve reachability but do not enforce the same isolation.** For example,
the earlier [name restriction header](../../../Silmaril/SSA/KrishnaswamiCAS/Nom/Restriction/Thms.lean)
also re-exports the RA simulation. The extra counts above measure headers
among the 688 current leaves. Historical-only headers are outside that count.

A separate traversal followed constant references through types, definitions
and private proofs from all current source declarations. Among those
declarations, the only reference outside the permitted source layers was
to `TypeModel.Rel.codiag`. The earlier generic `ContMonad.codiag` unfolds
through it to the same function `Sum.elim id Sum.inr`.

The `SSA.SC` spellings are aliases for existing kernel constants.
The SC layer exports 3,089 of them. RA reuses the SC names it needs and
adds 25, including `SSA.SC.CValidReg.run_triple_ra`. For example,
`SSA.SC.Std.sig` resolves to `SSA.Std.sigD16`. Isolated historical leaf
imports continue to use their historical names.

## Revision tables and checks

Of the 14 commits after `23870e57`, only `5d00234` (message passing)
and `9203de0` (layer split) change `lean/`. The Git trees at this pin
are `5ddba1f8f5d16ee89735dae92fca13df364cf225` for `lean/` and
`de93dcd0dd526b963280bcb4705b66de868f44db` for `notes/`.
The G1–G4 discussion in `notes/concurrent/refinement.md` is separate
from this Lean delta.

- [delta-message.tsv](delta-message.tsv) locates all 693 source imports
  by current path, previous path, SHA-256 and public header. It also
  identifies 12 changed layout or tool files and 35 notes. The move
  relocated 614 leaves. Applying the source move to all 688 pre-split
  leaves reproduced the final files byte for byte and preserved the
  order of all 1,533 direct imports after path substitution.
- To recover a kernel name, first apply [message-names.tsv](message-names.tsv),
  then the [earlier name tables](krishnaswami-cas-use.md#revision-and-checks).
  At each step use the longest component prefix once and leave unmatched
  names unchanged. There are 50 new public source names, 3,114 moved
  spellings and one revised proof of an existing statement.

Silmaril adapted imports, names and proof layout. Its
[message clients](../../../tests/ssa/krishnaswami/Message.lean) rule out
a stale read of 0 and inspect the owned resource. Its
[layer test](../../../tests/ssa/krishnaswami/Layers.lean) checks the
codiagonal and resolves every SC alias against the public tables.

```sh
lake build --wfail +Silmaril.SSA.KrishnaswamiMessage.Thms
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiMessage.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/krishnaswami/Message.lean
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/krishnaswami/Layers.lean
lake env lean -DwarningAsError=true -DautoImplicit=false --run tests/ssa/krishnaswami/ClosureAudit.lean 698 \
  KrishnaswamiMessage KrishnaswamiCASUse KrishnaswamiProtocols KrishnaswamiCAS KrishnaswamiAtomic \
  KrishnaswamiMarked Krishnaswami599 Krishnaswami9BA KrishnaswamiB387 KrishnaswamiDec16 \
  KrishnaswamiRevised KrishnaswamiExtensions Krishnaswami
node tests/ssa/krishnaswami/check_docs.cjs
```

The [audit](../../../tests/ssa/krishnaswami/ClosureAudit.lean) counts 688
leaves and ten historical topics. It checks the layer modules and private
proofs too. Only `propext`, `Classical.choice` and `Quot.sound` occur.

Comparison with Lean 4.34.0 matched 18,958 public source-associated types
including 11,500 explicit theorems, and 2,813 definition values. After
name translation, 915 types and 300 values needed a destination kernel
check of definitional equality. The rest matched structurally. This
excludes proof-term identity, private names and generated helper equivalence.
