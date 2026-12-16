# Using structural laws with the SC order on runs

**To frame a comparison, use `RunOrder.frame`. To forget temporary
names, use `RunOrder.forget_ret_iff`.** Both preserve the four
original observations and joint deadlock at the same observer state.

[Neel Krishnaswami][credit] defines the order in *ssa-v2*,
`notes/concurrent/refinement.md` §4.13. The [public release][release]
at `1df3cb17934d33043540b19d20eeca6dc938c1b3` calls it `SSA.Pool.LeR`.
`LeRet` sets the principal stop post to empty. The
[Silmaril theorems][api] connect that API to the
[fault-free order](no-fault.md) and prove the two structural parts of R5.
The [source comparison below](#what-the-later-source-proves) has a later cutoff.

## Which premise do I need?

`RunOrder.of_leR` always gives `NoFault.LeS`. For the converse,
choose a row. The two orders use the same names, owned part and
stop post. W1 means that support of a join is the union of the supports.

| Given a fault-free comparison from `c` to `d` | Theorem in `SSA.Refinement.RunOrder` |
| --- | --- |
| A run triple on each side, possibly with different return posts | `leR_iff`. No extra machine law or W1 needed. |
| A run triple for `d` and a constant stop post | `leR_fixed_iff`. No W1 needed. |
| A run triple for `d`, arbitrary indexed stop post and W1 | `leR_indexed_iff`. The missing condition is exactly `NoFault.Stops` for `c`. [Growth alone fails](stop-transfer.md). |
| Empty stop post, W1, equivariant formulas and no child return in `d` | `leRet_childStops_iff`. The same one-sided hypothesis suffices for `equivRet_childStops_iff`. For two regions use `leRet_region_iff` with W1. |

The order permits every return value and part. To carry a specific
post down the order, use [the separate transfer test](run-order-d5ca7124.md).
See [the domain proof](run-domain.md) for why a child that returns
can invalidate the converse on arbitrary trees.

## Forget names and add a frame

Krishnaswami’s `ValidRuns.frame` and `ValidRuns.forget` handle
the triples. The [independent structural laws](structural-order.md)
handle the observations. Both use W1 and equivariance of formulas.
Forgetting also needs equivariance of the machine and support of
both trees in the smaller set `D`.

For an indexed stop post `Sp`, `RunOrder.forget` takes one more
premise. If a permutation fixes `D` and the renamed part passes
`Sp` at the renamed reservation enlarged by `s`, the original part
must pass at the original reservation. For `LeRet` this is automatic.

**How the R5 proofs differ.** Krishnaswami proves both rules in
`SC/Thread/PoolLeRFrame.lean` at `9ea7938f`. His `LeRet.frame`
asks for threadwise `SafeRet` on both sides. `RunOrder.frame`
removes both premises. His `LeR.forget` accepts arbitrary indexed
stop posts given the two run triples at `D`. Here the stop-post
condition lets us derive those triples.

Save this example as `Client.lean`. It starts with a fault-free
comparison. Only the upper tree needs to exclude child returns.

```lean
module

import Silmaril.SSA.Refinement.RunOrder.Pool.Thms
import Silmaril.SSA.Refinement.Observations.Examples.Thms

open SSA SSA.Nom SSA.Pool SSA.Refinement SSA.Machine.DetCounter
open SSA.Refinement.Observations.Examples
attribute [local instance] parts tokens

example (c d : Program) (D s : Finset ℕ) (p f pf : Part ℕ World PUnit)
    (hc : Supports (↑D : Set ℕ) c) (hd : Supports (↑D : Set ℕ) d)
    (h : NoFault.LeS (mach ℕ) sem (fun _ => ∅) (D ∪ s) c d p)
    (child : Tree.ChildStops d) (join : SepAlg.Join p f pf) :
    Pool.LeRet (mach ℕ) sem D c d pf := by
  have le := (RunOrder.leRet_childStops_iff tok_w1 sem_equivariant child).mpr h
  have small := (RunOrder.forget_ret_iff tok_w1 sem_equivariant mach_equivariant hc hd).mp le
  exact RunOrder.frame tok_w1 sem_equivariant small join

#print axioms RunOrder.frame
#print axioms RunOrder.forget
#print axioms RunOrder.leR_indexed_iff
```

```sh
m=Silmaril.SSA.Refinement.RunOrder.Pool.Thms
make check CHECK_TARGETS="+$m +Silmaril.SSA.Refinement.Observations.Examples.Thms"
lake env lean -DwarningAsError=true Client.lean
lake env leanchecker --fresh "$m"
```

## What the later source proves

Krishnaswami’s revision `da1f1f589db1ecbf57c3c9aea6c0cb9a91b66d91`
has 15 commits after [B3′ at `311db28d`](designations-311db28d.md).
Eight of the 45 notes change. The Lean tree is
`61ba46c5d49f0ca9bc1362697d5379b2e948ae6b`, the notes tree
`d6d419638e490a4da7e4966e7ea5b6fa30fca3b0`. The file
`lean/SSA/SC/Thread/PoolLeR.lean` itself is unchanged from
[the released R0][hashes]. The new names in this table are **source
names**. The links identify independent public proofs.

| Source result | What it establishes |
| --- | --- |
| Refinement R3–R4 | `LeRet.dagger` compares [loops](context-order.md) with both bodies threadwise safe at a growing invariant. `LeR.fork` uses run validity of both nodes and comparisons at each child and parent split. The two-thread intermediate pool has no other live thread and no result. See [open-pool replacement](no-fault.md) and [why a third thread matters](intermediate-fault.md). |
| R5, equations and choice | `EqSem.poolR` uses `EquivR` **and** threadwise safety for the requested post on both sides. Under I0, `ceqReg_poolR_le_iff` identifies `r ⊕ r' = r'` with validity of both regions at the common type and pointwise refinement. The instance itself assumes local actions, W1, equivariance and no invention. It needs no I0. |
| Refinement R6 | `Machine.TEq.equivR` uses typed equality with growing posts. `LeR.of_cut` needs only run validity on both sides and framed first-segment refinement. Both use I0, which excludes defined actions with empty outcome sets. See [the independent endpoint proof, standard-machine I0 and necessity test](typed-endpoints.md). |
| R7, first two lock laws | `EquivR.newlock_destroy` and `acquire_release` use threadwise safety on both sides and a growing stop post. The round trip needs a full unheld lock. See [the independent region laws](thread-axioms.md) on the two-sided fault-free domain. |
| Invariant safety §4, L1 | `scRuns_roInv_leRet` uses W1, a run triple and comparison with a return or bottom at each input. Either the added assertion or every exit assertion must ignore the obligation lockset. `not_validP_ret_lockset` exhibits incompatible existential locksets even at an immediate return. With [K3’s segment premise][k3], Silmaril’s `scRuns_roInv` recovers the original token under W1. Both assertions may inspect the lockset. |
| Invariant safety §4, L2 | `CEqReg.validRuns_ofPool` and its symmetric form transport region validity along the existing annotated pool equality at the same precondition, possibly at a different exit type. They give no transfer of segment effects. |
| CAS §8.2 item 10 at `38a3f6c3` | `Ref.xPart` uses a generic `RAV.Erasure`. Ordinary `raPart` is its empty-clause instance. The atomic `aPart` has seven structural laws, seven thread clauses and a guarded observation clause. Only forgetting asks for equivariance of protocol application. [Cell erasure](mixed-safety.md) explains `NoCell`. [Guarded typing and physical pool safety](mixed-derivations.md) use separate instruction and read-only tests. |

For R3, R4 and R6 the source assumes W1, machine and formula
equivariance and no invention of names. R3, R4 and typed R6 also
use persistence. R5 proves I0 for the standard machine and lifts
it through thread observation. In the generic interface `ThrNames` interprets
the two thread sorts, and `postP` is shared with RA. Nine generic
RA modules move out of `RA/Atomic`. Earlier public imports stay valid.

**What remains conditional?** The [failure of unrestricted acquisition
exchange](thread-axioms.md#counterexample-in-the-syntax) rules out
validating the original law table in the new interpretation.
[Loop uniformity](context-order.md#changing-the-loop-state) depends
on the direction and on name retention. A calculus with run-only
equation premises, revised effects and a general atomic operation
rule remains a proposal at this cutoff.

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[release]: ../krishnaswami-run-safety.md
[api]: ../../../../Silmaril/SSA/Refinement/RunOrder/Pool/Thms.lean
[hashes]: ../delta-run-safety.tsv
[k3]: ../run-invariance.md#the-k3-safety-clause-holds
