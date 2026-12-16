# When a closed SC program is safe under release–acquire

**Yes, for the non-atomic model and a current owned view.**
[Neel Krishnaswami][credit] proposes this transfer in *ssa-v2*,
`notes/concurrent/ra/later.md` §8, lines 242–288, at
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`.
He withdraws the read-before-join separation at that revision.
The [SC counterexample to the premise][early] explains why. A parent that
gave away the cell fails the local read check even before the child writes.

The results below are new Silmaril proofs of the [closed-program sketch][pin].
They use Krishnaswami’s unchanged [history model][over], view invariant,
scheduler and nominal outcomes. The RA sources are unchanged from the
[preceding import][runs]. The [closed SC simulation][sc] supplies the
facts about the scheduler without views.

## Choose a result

Import `Silmaril.SSA.Refinement.ClosedOver.Thms` and use the namespace
`SSA.Refinement.ClosedOver`. Let `R : RAV.Over M Mem`. The entry premises are

- `Pool.ValidRuns M sem Post (fun _ => ∅) s c (h, emp)`. This is validity
  of the annotated SC main thread on runs, including local fault checks.
  The thread starts without tokens and cannot stop instead of returning.
  It can fork children that stop.
- `R.CurAt V h m`. Some part of the RA memory `m` erases to `h` and has
  a current view `V`. The complementary memory is idle. Its view may be stale.

The machine runs `St.init (Tree.forget c)` with `Views.init V`.
No separate SC scheduler safety proof, global race-freedom assumption,
support bound on the frame, or monotonicity of `Post` is needed.

| Question | Public theorem and guarantee |
| --- | --- |
| Can any prefix end in a fault? | [`not_faults`][safety] excludes `RPoolFaults`, including a fault at entry. |
| What does SC observe? | [`outR_erase`, `deadlocks_iff`][safety] give equality after erasing return memories and preserving possible divergence. Deadlock agrees separately because legacy `outR` omits it. |
| Which SC run justifies an exit? | [`Linked.exits`][api] gives a fresh RA representative, a completed `RunG` with the same binders, a fitting final pool and a main outbox entry satisfying the original indexed post. |
| What survives in memory? | [`exits_frame`][api] keeps the concrete frame even in the unrenamed exit. In a representative avoiding any finite set, memory splits as `(pm · r) · f`. The final view extends the initial one and is current on `pm`, the main thread’s returned part. |
| Can I use the existing triples? | [`poolTripleV`, `poolTripleF`][api] lift a fixed post at every input of a precondition. The second drops the view and uses finite support of the post. |
| Can I replace one closed tree with another? | [`equiv`][api] uses `NoFault.EquivS`, validity on one side and I0 (no SC action returns `some ∅`). Both RA starts exclude faults and agree on erased outcomes and deadlock. I0 is only used for this two-program comparison. |

## Why the run argument works

[The invariant][inv] combines the SC relation `ClosedOutcomes.Related` with
Krishnaswami’s `CurAll` for live threads, free locks and stopped children.
It keeps the main thread live until the scheduler finishes. At a selected
action the local SC permission and current view discharge `Over.act_safe`.
The SC relation excludes the other immediate faults.

[`Linked.forward`][safety] follows one RA step with fresh binders. It uses
the [ownership products][products] for each transfer. A join may first
retire its child on the SC side. For unrestricted [fault prefixes][faults]
and [exits][exits], freshen the RA suffix at each step. This leaves the
indexed SC post alone. At return, [capture the current part][ret], record
it in the outbox and retire the remaining threads. Check the post at that
final knowledge set.

Equality of `Res.mk` accounts for bound names. We make no claim that an
arbitrary spelling of fresh names satisfies a name-sensitive post, or that
the final view is current on the leftover memory `r` or the frame `f`.
Partial validity allows divergence and deadlock. These results do not
compare raw histories, open RA observers or atomic actions outside `Over`.

## Check a returning program and the currency premise

In [Krishnaswami’s N5][n5] a child takes a zero cell and stops. The parent
joins, reads and returns. The join annotation admits other values, so
`Std.n5_not_safeD` rules out the older nodewise proof for this exact post.
[`n5_triple`][client] gives the zero-cell guarantee in every frame.
`n5_exits` and `n5_lift` also exhibit a returning run with an empty frame.
`stale_read` pairs an SC-valid read with an immediate RA fault at view zero
on the standard history of the same singleton.

Save the following as `Client.lean`.

```lean
module

import Silmaril.SSA.Refinement.ClosedOver.Examples

open SSA SSA.RAV SSA.Refinement.ClosedOver

example (l : ℕ) (V : RA.View ℕ) (m : RAV.Mem ℕ)
    (hc : (overT ℕ).CurAt V (Heap.single l (.num 0)) m) :
    ¬ RPoolFaults (overT ℕ).MR (St.init (Tree.forget (Std.n5 l)), Views.init V) m :=
  not_faults (Std.n5_validRuns (Finset.mem_singleton_self l)) hc

#check n5_lift (7 : ℕ) {7, 8}
#check stale_read (7 : ℕ)
#print axioms not_faults
#print axioms Linked.exits
#print axioms poolTripleV
#print axioms equiv
#print axioms n5_lift
```

```sh
topic=Silmaril.SSA.Refinement.ClosedOver.Examples
make check CHECK_TARGETS="+$topic"
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
lake env leanchecker --fresh "$topic"
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[pin]: pool-rules-865fa836.md#can-sc-validity-rule-out-ra-races
[runs]: ../krishnaswami-runs.md
[early]: resource-bounds-5f29657e.md#why-the-read-before-join-fails
[sc]: closed-outcomes.md
[over]: ../../../../Silmaril/SSA/KrishnaswamiDec16/RA/Over/Defs.lean
[inv]: ../../../../Silmaril/SSA/Refinement/ClosedOver/Defs.lean
[api]: ../../../../Silmaril/SSA/Refinement/ClosedOver/Thms.lean
[safety]: ../../../../Silmaril/SSA/Refinement/ClosedOver/Safety.lean
[products]: ../../../../Silmaril/Proofs/SSA/Refinement/ClosedOver/Products.lean
[faults]: ../../../../Silmaril/Proofs/SSA/Refinement/ClosedOver/Safety.lean
[exits]: ../../../../Silmaril/Proofs/SSA/Refinement/ClosedOver/Exits.lean
[ret]: ../../../../Silmaril/Proofs/SSA/Refinement/ClosedOver/Return.lean
[n5]: ../../../../Silmaril/SSA/KrishnaswamiRuns/Std/ValidNotSafe/Thms.lean
[client]: ../../../../Silmaril/SSA/Refinement/ClosedOver/Examples.lean
