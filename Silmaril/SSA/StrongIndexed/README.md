# Strong monads in Neel Krishnaswami’s EEC† models

**Neel Krishnaswami** wrote *ssa-v2*, including the two indexed fragments,
the Elgot operators, the Set model and the proofs of interpretation used
here. The source revision is `80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [source notice](../../../NOTICES/KrishnaswamiSSA/README.md) and
[sequential coverage ledger](../../../docs/projects/compilers/ssa-v2/sequential.md).

This topic adds proofs of the questions in `notes/proofs.md` §10 items
1–2 and the Set algebra facts in item 3. The pinned development remains
in namespace `SSA`. Names below belong to `Silmaril.SSA.StrongIndexed`.
For instance, import `Silmaril.SSA.StrongIndexed.Closed.Thms` to use
`Silmaril.SSA.StrongIndexed.Closed.exists_elgotModel`.

## From a model to its monads

Start with Krishnaswami’s [`SSA.Model`](../Krishnaswami/Cat/Model/Thms.lean)
over a cartesian monoidal base with `SSA.Distributive`. Write
`C(P,Q)` for its hom object and `I, R` for the unit and answer.

| Source in *ssa-v2* | New API and conclusion |
| --- | --- |
| `notes/lambda-iter-and-eec.md` §5.1 | [`adjunction`](Adjunction.lean) constructs the ordinary Mathlib adjunction `F ⊣ U` by transposing maps out of a copower. `F A = A · I` and `U P = C(I,P)`. |
| `notes/proofs.md` §8.2, §10 item 2 | [`direct`, `label`](Defs.lean) have carriers `C(I,A · I)` and `C(A ⋔ R,R)`. The direct monad is the adjunction monad. Its strength pairs the parameter with the generic computation. The label monad uses the dual model. |
| `notes/lambda-iter-and-eec.md` §5.3 and `notes/proofs.md` §8.3 | [`direct_eq`, `label_eq`, `directElgot_eq`, `labelElgot_eq`](Thms.lean) identify the **entire** indexed structures. `bind_eq` and `label_bind_eq` give the sequencing equations. `elgotModel_iff` characterizes the existence of both iterators on a fixed model. |
| `notes/proofs.md` §8.10 | [`monadIso`](Isomorphism/Thms.lean) converts any indexed Freyd equivalence into an isomorphism of Mathlib monads. `monadIso_strength` and `monadIso_dagger` give the additional compatibility laws. Dagger agreement needs agreement of the chosen indexed iterators. |

For label comparisons use the same isomorphism API with `M.dual`.
A general model may induce different direct and label monads, with
independently chosen iteration. The equality results compare each
fragment with its own induced monad.

## From a monad to a two-sided model

This addresses `notes/lambda-iter-and-eec.md` §§5.4, 7 item 2 and
`notes/proofs.md` §§8.9–8.10, 10 item 1. There are three entry points.

1. **Closed base.** Given a strong Elgot monad `L`, use
   [`Closed.elgotModel` or `Closed.exists_elgotModel`](Closed/Thms.lean).
   In addition to cartesian distributivity, the base needs exponentials
   and equalizers. The ordinary Eilenberg–Moore category needs
   coequalizers. [`Closed.coequalizersOfPreserves`](Closed/Bicartesian.lean)
   supplies these if the base has them and the functor preserves them.
   The construction allows hom universe `v` and object universe `max u v`
   so that the algebras fit in the object universe of `SSA.Model`.
2. **Other distributive bases.** Use
   [`exists_elgotModel_iff`](Isomorphism/Characterization.lean) for an
   exact criterion. Supply a one-sided `SSA.Model`, algebra operations
   on the carriers `C(I,P)` for which evaluation in any context is
   linear, fullness on ordinary maps out of `A · I`, and the free
   algebras in the essential image. These are
   [`Actions` and `HasFree`](Realization/Defs.lean). The proof also
   recovers these data from any realizing model. `indexed_iff_iso` and
   `indexed_iff_algebras` give the one-sided versions. `exponential`
   and `exponential_natural` show that any realization must represent
   the functor `Γ ↦ V(Γ × A, L B)` for every `A,B`.
3. **Families.** [`Families.setElgotModel`](Families/Thms.lean) realizes
   arbitrary families of Set monads with strong Elgot structure over
   the corresponding product of copies of Set. Open the `Families`
   scope for the pointwise cartesian and distributive instances. The
   effects and iteration here act separately in each component.

For the closed case, [`Closed.decode`](Closed/Hom.lean) represents algebra
maps linear in their second argument by an equalizer.
[`Closed.intoPower`](Closed/Powers.lean) lifts exponentials to powers.
[`Closed.uncop`](Closed/Copowers.lean) constructs copowers by coequalizing
two maps of free algebras and proves universality in every context.
`Closed.binaryCoproducts` derives ordinary binary sums from coequalizers.
[`Closed.model`](Closed/Model.lean) uses these constructions on Mathlib
algebras. `Closed.freeIso` identifies the copower of the free unit with
the free algebra **up to algebra isomorphism**, as required by §11.3.

[`realize`](Realization/Thms.lean) pairs the computation category with
its opposite, with distinguished objects `(I, top)` and `(top, I)`.
`kdEquiv`, `klEquiv`, `realize_itD` and `realize_itL` compare both
fragments and their iteration. For the closed construction pass
`Closed.actions L.toStrongMonad` and `Closed.hasFree L.toStrongMonad`.
[`interp_direct`, `interp_label_lbl`, `interp_label_reg`](Realization/Fragments.lean)
adapt Krishnaswami’s `lean/SSA/Model/KleisliFragments.lean` argument
using his syntax and interpretation. They retain heterogeneous equality
across interpreted types. `interp` installs a common Kleisli
interpretation of the effectful instructions in both fragments.

## Set and the standard algebra facts

[`SetAlgebras.existsUnique_strength`](SetAlgebras/Strength.lean) constructs
the strength for any Set monad and uses Krishnaswami’s
`SSA.KleisliModel.strength_apply` to prove uniqueness (§8.10).

For `notes/proofs.md` §0.4, open the `SetAlgebras` scope to work in
the category of Krishnaswami’s `SSA.Alg T`.
[`SetAlgebras.equivalence`](SetAlgebras/Defs.lean) connects it to Mathlib’s
`T.Algebra`. For any small diagram, the generators are the disjoint
union of the carriers. The relations impose the operations of each
algebra and identify each generator with its image along every diagram
arrow. [`SetAlgebras.isColimit`](SetAlgebras/Thms.lean) uses the original
quotient in `lean/SSA/Model/Alg.lean`. `desc_gen` computes the mediating
map on each generator. The results include `complete`, `cocomplete`,
`em_complete`, `em_cocomplete`, `free_preserves` and `freeHomEquiv`.
For `Type u`, small means that the diagram’s objects and arrows fit in
universe `u`. There is no rank assumption on the monad.

## Scope and checks

The closed-base conditions are sufficient. The general criterion does
not assert that distributivity alone supplies an enriched algebra model.
Iteration must be supplied on the monad or the indexed fragment.
The Set colimit construction uses classical quotients. The results here
do not address Moggi’s full equational calculus or compiler validation.

[Checked examples](Tests.lean) use the full powerset monad on infinitely
many generators and a product of two copies of Set where a context
without global elements still distinguishes computations.

```sh
lake --wfail build Silmaril.SSA.StrongIndexed.Tests
lake env leanchecker --fresh Silmaril.SSA.StrongIndexed.Tests
```

## Background

Krishnaswami cites Jad Elkhaleq Ghalayini’s *Categorical Imperative
Programming*, [Ghalayini and Krishnaswami on SSA](https://arxiv.org/abs/2411.09347v2)
and [Egger, Møgelberg and Simpson on linear-use CPS](https://arxiv.org/abs/1209.4268v2).
His [strong monad definitions](../Krishnaswami/Cat/ElgotMonad/Thms.lean)
credit Kock and Moggi. The new proofs use Mathlib’s adjunctions,
Eilenberg–Moore algebras and categorical limits.
