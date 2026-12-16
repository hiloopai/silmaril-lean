# Sequencing and iteration on open-pool classes

**Neel Krishnaswami** wrote *SSA v2* and *The concurrent calculus*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[source notice](../../../NOTICES/KrishnaswamiSSA/README.md) and
[third-party references](../../../docs/ssa/guides/ssa-krishnaswami.md#sources-cited-by-the-development).
The domain, quotient operations, proofs of independence and impossibility
results below are new Silmaril work. They leave the source theory unchanged.

**Can the class of a loop body determine the class of the loop?**
For [`SSA.PoolBisim.PoolClass`](../PoolBisim/Defs.lean), which compares all
resource parts, safety from the empty part and a finitely supported lift
suffice. Without the safety restriction even two states give a
counterexample. The same distinction holds for sequencing. A second
[typed API](#programs-that-need-resources) uses the existing
`SSA.PoolBisim.safePoolSetoid` when a program needs resources at entry.

**Does this give a complete Elgot monad?** General uniformity fails
even on the safe quotient. [`Bounded.model`](#a-complete-elgot-model)
recovers all the laws by restricting the names that a computation
can return. It admits every safe arrow with discrete results.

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
| `eq_iff_equiv_emp` | Test safe representatives at the empty resource and a common support. By the frame rule P1 this determines all-parts equality. |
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
  even when the state changes at every silent round. `dagger_dinat`
  allows regrouping alternating rounds.
* `Arrow.dagger_injective` proves uniformity for a finitely supported
  injection `t : Z → X`. Equality of the bodies after reindexing is
  required only in the quotient. `dagger_factors` also allows many-to-one
  maps when one lift of the source, after applying `id + t` to results,
  gives identical **trees** on each fiber. The proof extends that family
  to the target states, using the original target lift outside the image.
* `Arrow.dagger_of_resumption_square` allows arbitrary finitely supported
  state maps when one pair of safe lifts makes the square commute in
  Krishnaswami's G4 resumption monad. It uses `Machine.resCongr.unif`
  and the safe bisimulation theorem.

Uniformity for arbitrary many-to-one maps from a quotient square alone
is **false even on this safe domain**. Neither progress nor fairness is
assumed.

### Which parts of uniformity survive?

Import [Transport.Thms](Transport/Thms.lean). Write `g` for the source
body on `Z`, `f` for the target body on `X` and `t : Z → X` for a
finitely supported map. Assume that, for every input `z`, running
`g z` and applying `t` to feedback gives the same **pool class** as
`f (t z)`. The target loop starts at `t z`.

| Declaration in `Arrow` | Result |
| --- | --- |
| `dagger_compare` | The target's observations are included in the source's for all four tests. Termination and finite environment coverage agree in both directions. This holds for **any** pair of safe lifts at every part, from one common finite set of known names. |
| `dagger_keepsNames` | Full equality if all names lost by `t` belong to one finite parameter set. |
| `dagger_discrete` | Full equality for a discrete source state space, including many-to-one maps. The target may carry names. |
| `dagger_of_preserved` | Full equality at a given input if one source lift preserves a supported feedback invariant under which the parameters, the mapped value and the owned part account for every source name. The initial input and empty part must satisfy the invariant. |
| `dagger_of_invariant`, `dagger_of_invariant_rev` | Use a `Pool.UnifHyp` or `Pool.UnifHypRev` directly. Both use `Pool.KeepsNames` on the source invariant. |

These are new quotient applications of
[Neel Krishnaswami's later comparison theorems](../../../docs/ssa/guides/ssa-pool-comparison.md#source-correspondence).
The original pool rules are `Pool.Le.unif'`, `showsFin_unif_equiv` and
`Pool.Equiv.unif`. The revised hypothesis implies the pinned one by
`UnifHypRev.toPinned`. The resulting classes always belong to the
original quotient. The premises do not require a square of equal trees.

### Forgetting a private name

[NameLoss.Thms](NameLoss/Thms.lean) uses the existing
[pool uniformity counterexample](../../../docs/ssa/guides/ssa-pool-uniformity.md).
The projection `forgetKey : ℕ × ℤ → ℕ` keeps the round index and
discards a private name. Both bodies are safe from the empty part.
The source can pass the private name to its next round to extend a
linked chain. The target has to descend through well-founded ranks.
Every individual projected round can be matched, even beside an
environment that moves infinitely often.

The original square was proved at an invariant where the parent's
world is empty. `NameLoss.commutes` uses `eq_of_equiv_emp` to extend
it to the **actual quotient**, including every resource part and
every input. `NameLoss.separates` converts a hypothetical equality
of loop classes into a comparison at the initial empty part. Only
the linked loop has the `DivAt` observation there. This refutes
general uniformity (`NameLoss.no_uniformity`). `NameLoss.no_elgot`
rules out any `SSA.ElgotMonad` admitting these rounds, identifying
this square and recovering both loop classes by one observation map.

The two locality conditions matter here. The base actions can block
but never fault. Hence `NameLoss.localEnabled` proves
`PoolBisim.LocalEnabled`, and the
[`resToPool`](../PoolBisim/Thms.lean) projection from G4 is defined
and surjective. `NameLoss.resToPool_not_injective` proves that it
identifies distinct resumptions at result type `Unit ⊕ ℕ`. Otherwise
the square would already commute in G4, contrary to the loop
separation. The machine satisfies persistence but fails the stronger
`Machine.LocalAct` condition. The example leaves Krishnaswami's G4
theorem and the question for machines with local actions intact.

## A complete Elgot model

Import [Bounded.Thms](Bounded/Thms.lean). `Bounded.model H` has type
[`SSA.ElgotMonad 𝔸`](../Krishnaswami/Seg/Elgot/Defs.lean). Its carrier
is a subtype of `PoolClass`, with the same equality and observations.
This is a new construction. It uses the same machine hypotheses
as the safe API and places a restriction on programs.

* [`Returns M sem d m`](Bounded/Defs.lean) requires determined-split
  safety at every part whenever the known names include `d`. The
  main thread cannot stop. If it returns a value, `d` supports that
  value. `Comp` contains classes having at least one such representative
  for some finite `d`.
* [`Bound M sem s a`](Bounded/Defs.lean) requires a common support
  `s` of the tree family. If `d` contains `s` and supports input
  `x`, the computation `a x` satisfies `Returns M sem d`.
  The family may carry input names through to its output. It may
  allocate fresh names internally. There is no bound on the number
  of rounds, resources, forks or internal names.
* An admissible map has one lift with such a common bound.
  `realize` packages an existing safe arrow once a lift and bound
  are given. `covers_discrete` does this for every safe arrow whose
  result type has trivial permutation action.
* `observe_injective` shows that forgetting the membership proof
  preserves and reflects equality. `observe_ret`, `observe_bind`
  and `observe_dagger` compute in the original quotient. Given
  admissibility, any safe lift calculates the operations. The total
  [operations](Bounded/Operations/Thms.lean) return the class of
  silent divergence for inadmissible maps. The source interface
  requires the laws only on admissible maps.

For `Bounded.dagger_of_bound`, only the **source** lift needs the
bound. Fix an initial state `z`. The invariant requires every later
state to be supported by `s ∪ supp z`. This finite set can serve as
parameters for `KeepsNames` whatever the supported map does. The
quotient square alone then suffices. The model also checks closure
under parameterized bind, the three Kleisli equations, unfolding,
naturality and codiagonal for unguarded iteration.

[The separating example](NameLoss/Bounded/Thms.lean) locates the
restriction. `NameLoss.no_bounded_source` rules out **every**
bounded lift of the linked arrow. `rankedFamily`, `admitted`
and `ranked_dagger` admit the fresh allocation of the ranked
target and reproduce its loop class. [Checks](Checks.lean) runs
that same round with an extra name field reset to a fixed parameter.
The square and the loop equality now both hold for `forgetKey`.

## Programs that need resources

Import [Typed.Thms](Typed/Thms.lean). These declarations are relative
to `QuotientIteration.Typed`. An assertion `P D` describes the allowed
input and resource pairs at known names `D`.

* `Entry s P` packages known names containing the finite support `s`,
  an input supported by those names, and a part satisfying `P`.
* A `Family M sem s P Q` gives **one** supported implementation, indexed
  only by input, with return postcondition `Q` at each legal entry and
  empty stop postcondition for the main thread.
* `Family.proj` forms a `Class`. Use `eval a e` to obtain the existing
  typed pool class at entry `e`. By `eval_injective` the evaluations
  determine the class. Arbitrarily choosing an unrelated tree at each
  resource or name set need not give a family.
* `seq H hQ` needs the intermediate assertion to grow with the known
  names. `dagger H hP` needs this property of the invariant `P`.
  A `Round Q P` returns an exit satisfying `Q` or a new input and
  resource satisfying `P`. The derived loop retains `Q`, even if it
  is not monotone. `seq_proj` and `dagger_proj` compute by tree
  operations on any representatives.
* `id_seq`, `seq_id` and `seq_assoc` give the typed Kleisli laws.
  `dagger_fix` unfolds a class through `resume`. This law also assumes
  monotonicity of `Q` to allow sequencing at the round postcondition.
  `widen` moves classes to a common support, such as the union of two
  supports. `eval_widen`, `widen_seq` and `widen_dagger` show what it
  preserves.

`Family.proj_eq_of_toRes` and `Family.proj_eq_of_toPool` transfer equalities
on the inputs of legal entries. For the universal precondition,
`Family.proj_eq_iff_toPool` proves that typed family equality agrees
exactly with pointwise equality in `PoolClass`. At a restricted
precondition the typed quotient makes no comparison outside that domain.

The [positive-resource example](Positive/Thms.lean) uses the check
action of `PoolBisimCounter`. Its first round checks a natural-number
resource and advances to a second round that exits. `Positive.first_loop`
calculates the resulting tree. `Positive.safe_iff` proves positivity
is necessary and sufficient for safety with a positive exit resource.
`Positive.first` supplies a legal entry of size one.
`Positive.not_safe_empty` excludes this **representative** from the
empty-part API even with unrestricted returns.

## Why unrestricted descent fails

Import [Fork.Thms](Fork/Thms.lean). The [example](Fork/Defs.lean) reuses
the machine, action interpretations and divergence witnesses from
[PoolBisimCounter](../../../docs/ssa/guides/ssa-pool-bisim-counter.md).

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
| *The concurrent calculus*, model §§5.8–5.10, theorems G4 and P7 | [Seg.Res](../Krishnaswami/Seg/Res/Thms.lean) uses [Seg.Quot](../Krishnaswami/Seg/Quot/Thms.lean). [PoolBisim](../../../docs/ssa/guides/ssa-pool-bisim.md) compares resumptions with open-pool tests. |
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
an immediate exit, a silently diverging loop and typed unfolding
at a positive resource. It also checks a many-to-one projection
in the complete Elgot model. It imports all theorem headers including
the counterexamples.

```sh
lake build --wfail +Silmaril.SSA.QuotientIteration.Checks
make check CHECK_TARGETS=+Silmaril.SSA.QuotientIteration.Checks
lake env leanchecker --fresh Silmaril.SSA.QuotientIteration.Checks
```
