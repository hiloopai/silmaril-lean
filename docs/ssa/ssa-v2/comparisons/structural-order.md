# Framing resources and forgetting known names

**Neel Krishnaswami**, [*ssa-v2*][notice], `notes/concurrent/refinement.md`
§§4.2, 4.11–12 (O1–O2), revision
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`,
blob `041188afdbbe691886434d74f2f4a221e96da4f2`.

Both structural rules hold on the [no-fault domain][domain] with
the fifth observation of joint deadlock. Neither rule needs a typing
derivation for either tree, or a return post for the children.

| Rule in [`SSA.Refinement.Reorder`][api] | Assumptions and conclusion |
| --- | --- |
| `domain_frame`, `frame` | W1 and equivariance of formulas. If `Join p f pf`, domain membership and comparison at `p` extend to `pf` for the empty stop post. |
| `domain_forget`, `forget`, `forget_iff` | Also equivariance of the machine. If `D` supports each tree, comparison at `D ∪ s` is equivalent to comparison at `D`. The same arbitrary stop post is used throughout. |

In the frame proof, the observer takes the frame from the principal.
W1 ensures this observer still has a named start. The
[empty-stop theorem][stop] gives the missing premise of Krishnaswami’s
[frame simulations][sim] from fault freedom alone. Each simulation
reflects deadlock, so the two together preserve it. The live ids agree
in all three phases of the frame relation, including the phase when
the principal’s return waits in the outbox.

For forgetting, a run from the smaller start survives extra knowledge
up to a permutation fixing the starting names. The proof transfers a
putative fault by `LFault.rename`. It compares the pools with extra
knowledge, drops that knowledge, then restores the observer endpoint.
There is no claim that an arbitrary name-indexed **return** post
survives this operation.

These proofs adapt Krishnaswami’s `PoolFrameRun`, `PoolShows`,
[`PoolValidFrame`][frame] and [`PoolValidForget`][forget] under
`lean/SSA/SC/Thread/`. The last two concern a run-valid triple for
one program. At `899e2461a94d6d3108c5cbcc73d59fafacb5d69e` he also
proves `local_first_sound` and factors the four-observation
sequencing proof through `ShowsLe.bind_left_poolLe`. For joint
deadlock, see [local scheduling][stop] and [sequencing][context].

## Reproduce

Save this as `Structural.lean` outside the library. The client
forgets temporary names and frames a compatible part in one step.

```sh
make check CHECK_TARGETS=+Silmaril.SSA.Refinement.Reorder.Structural.Thms
lake env lean -DwarningAsError=true Structural.lean
lake env leanchecker --fresh Silmaril.SSA.Refinement.Reorder.Structural.Thms
```

```lean
module
import Silmaril.SSA.Refinement.Reorder.Structural.Thms
import Silmaril.SSA.Refinement.Observations.Examples.Thms

open SSA SSA.Nom SSA.Pool SSA.Refinement SSA.Machine.DetCounter
open SSA.Refinement.Observations.Examples
attribute [local instance] parts tokens

example (c d : Program) (D s : Finset ℕ) (p f pf : Part ℕ World PUnit)
    (hc : Supports (↑D : Set ℕ) c) (hd : Supports (↑D : Set ℕ) d)
    (h : NoFault.LeS (mach ℕ) sem (fun _ => ∅) (D ∪ s) c d p)
    (join : SepAlg.Join p f pf) :
    NoFault.LeS (mach ℕ) sem (fun _ => ∅) D c d pf :=
  Reorder.frame tok_w1 sem_equivariant
    (Reorder.forget tok_w1 mach_equivariant sem_equivariant hc hd h) join

#print axioms Reorder.frame
#print axioms Reorder.forget_iff
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/Refinement/Reorder/Structural/Thms.lean
[sim]: ../../../../Silmaril/SSA/KrishnaswamiRuns/Thread/PoolFrameRun/Thms.lean
[frame]: ../../../../Silmaril/SSA/KrishnaswamiPoolLaws/Thread/PoolValidFrame/Thms.lean
[forget]: ../../../../Silmaril/SSA/KrishnaswamiPoolLaws/Thread/PoolValidForget/Thms.lean
[stop]: reorder.md
[domain]: no-fault.md
[context]: context-order.md
