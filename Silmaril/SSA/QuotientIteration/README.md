# Sequencing and iteration on open-pool classes

**Neel Krishnaswami** wrote *SSA v2* and *The concurrent calculus*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[source notice](../../../NOTICES/KrishnaswamiSSA/README.md) and
[third-party references](../../../docs/projects/ssa-krishnaswami.md#sources-cited-by-the-development).
The domain, quotient operations, proofs of independence and impossibility
results below are new Silmaril work. They leave the source theory unchanged.

**Can the class of a loop body determine the class of the loop?**
Yes for finitely supported families with safe representatives. In general,
even two states give a counterexample. The same distinction holds for
sequencing. Both answers use the existing
[`SSA.PoolBisim.PoolClass`](../PoolBisim/Defs.lean) throughout.

## API

Import [QuotientIteration.Thms](Thms.lean) or
[QuotientIteration.Laws.Thms](Laws/Thms.lean). Names below are relative
to `Silmaril.SSA.QuotientIteration`. Let `H : Hypotheses M sem` supply
the assumptions of Krishnaswami's pool congruence rules. These are W1
for the nominal separation algebra, persistence of each machine action,
equivariance, no invention of names and equivariance of formula meanings.
Atoms have decidable equality and form an infinite type.

| Declaration | Use |
| --- | --- |
| `Safe M sem m` | Prove `Pool.SafeRet` from the empty part at some finite set of known names. Main-thread returns are unrestricted. The main thread cannot stop. A forked child may stop with its prescribed postcondition. |
| `Eligible a` | Give **one** safe representative of the class `a`. |
| `Lift f g` | Give one finitely supported tree family `g` with safe values projecting pointwise to `f`. |
| `Arrow M sem X Y` | A function `X → PoolClass M sem Y` with a proof that such a lift exists. Use `Arrow.ofTree` when starting with trees. `Arrow.ext` compares only the resulting classes. |
| `bind a ha k`, `bind_eq` | Sequence an eligible class with an arrow. Compute with **any** safe representative and admissible safe continuation lift. |
| `Arrow.seq H f g`, `Arrow.dagger H f` | Compose two arrows, or iterate a body with results in `Y ⊕ X`. Left exits and right repeats. Both operations produce arrows. |
| `Lift.seq`, `Lift.dagger` | Compute an output lift from any input lifts. `Arrow.seq_run` identifies composition with class bind. |
| `eq_of_toRes_eq` | Equality in the original resumption monad implies equality of safe representatives in the pool quotient. |

For example, given `hf : Lift f.run body`, the term
`((Lift.dagger H hf).2 x).2` proves that projecting
`SSA.FsTree.dagger body x` gives `(Arrow.dagger H f).run x`.
The operations are noncomputable. They select lifts with classical choice.
`bind_congr` and `dagger_congr` prove independence of all such choices.
There is no assumption that every representative of an eligible class is safe.

## Equations and scope

* `Arrow.id_seq`, `seq_id`, `seq_assoc` give the Kleisli equations.
* `Arrow.dagger_fix`, `dagger_nat` and `dagger_codiag` give unfolding,
  composition on exits and flattening of nested loops. `dagger_pure_left`
  returns immediately. `dagger_pure_right` produces the class of bottom
  even when the state changes at every silent round.
* `Arrow.dagger_injective` proves uniformity for a finitely supported
  injection `t : Z → X`. Equality of the bodies after reindexing is
  required only in the quotient. `dagger_factors` also allows many-to-one
  maps when one lift of the source, after applying `id + t` to results,
  gives identical **trees** on each fiber. The proof extends that family
  to the target states, using the original target lift outside the image.

Uniformity for arbitrary many-to-one maps from a quotient square alone
remains open on this safe domain. We therefore do not claim a complete
Elgot monad of safe pool classes. Safety from the empty part is a
sufficient condition for operations on classes that compare **all** parts.
Programs requiring a particular resource may still use the source's
typed invariant rules directly. Neither progress nor fairness is assumed.

## Why unrestricted descent fails

Import [Fork.Thms](Fork/Thms.lean). The [example](Fork/Defs.lean) reuses
the machine, action interpretations and divergence witnesses from
[PoolBisimCounter](../../../docs/projects/compilers/ssa-pool-bisim.md).

1. One continuation increments its resource then blocks. The other
   blocks immediately. Both are safe, and `Fork.parents_eq` proves
   equality at every part by the typed bisimulation theorem.
2. Prepend a fork whose parent returns immediately. Its child checks
   whether the whole has a positive resource and then diverges.
   The child faults on its empty part alone. After sequencing, only the
   incrementing parent can enable this divergence from the empty start.
3. `Fork.bind_gap` and `Fork.no_bind` refute any operation on raw classes
   computing tree bind on all supported inputs, even for constant
   continuations. `Fork.bodies_eq`, `Fork.loop_gap` and `Fork.no_dagger`
   encode the same failure using a fork round and a continuation round.

The machine satisfies `Fork.hyp`. The theorem `Fork.not_localEnabled`
shows that it violates `PoolBisim.LocalEnabled`. The example distinguishes **unmasked** pool
divergence, even though a possible fault masks both scheduler outcomes.
It does not refute Krishnaswami's typed laws or settle unrestricted
descent under the additional local enabling hypothesis.

## Source correspondence

| Source in *SSA v2* | Role in the new proof |
| --- | --- |
| *The concurrent calculus*, model §§5.8–5.10, theorems G4 and P7 | [Seg.Res](../Krishnaswami/Seg/Res/Thms.lean) uses [Seg.Quot](../Krishnaswami/Seg/Quot/Thms.lean). [PoolBisim](../../../docs/projects/ssa-pool-bisim.md) compares resumptions with open-pool tests. |
| *The concurrent calculus*, P4, and the earlier assertion monad note §§4.7–4.9 | [PoolSeq](../Krishnaswami/Thread/PoolSeq/Thms.lean), [PoolCong](../Krishnaswami/Thread/PoolCong/Thms.lean) and [PoolLoopCong6](../Krishnaswami/Thread/PoolLoopCong6/Thms.lean) transfer all four observations at safe parts, including both infinite cases. |
| [SafeDNames](../Krishnaswami/Thread/SafeDNames/Thms.lean), [SafeDLaws](../Krishnaswami/Thread/SafeDLaws/Thms.lean) | `safe_at` forgets auxiliary names at the empty part and frames to any part. `equiv_at` then applies the original pool order at any common support. This works even when different inputs need different names. |
| [Seg.Trees](../Krishnaswami/Seg/Trees/Thms.lean), [Seg.Elgot](../Krishnaswami/Seg/Elgot/Defs.lean) | The chosen iterator and equations come from finitely supported trees. The quotient construction of G4 requires closure under the full uniformity rule. |

The pool tests are completed configurations, reachable environment states,
possible divergence after the last move and infinite runs with infinitely
many marked moves. The comparison retains all four. The resumption
reference in Krishnaswami's notes is [Goncharov, Rauch, Schröder and
Jakob](https://arxiv.org/abs/1405.0854v4).

## Checking

[Checks](Checks.lean) includes distinct representatives of one arrow,
an immediate exit and a silently diverging loop. It imports both theorem
headers including the counterexamples.

```sh
lake build --wfail +Silmaril.SSA.QuotientIteration.Checks
make check CHECK_TARGETS=+Silmaril.SSA.QuotientIteration.Checks
lake env leanchecker --fresh Silmaril.SSA.QuotientIteration.Checks
```
