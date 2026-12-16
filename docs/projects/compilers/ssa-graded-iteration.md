# Graded iteration in Neel Krishnaswami’s SSA calculi

Neel Krishnaswami’s *λ_iter, EEC with iteration, and the label calculus*
reduces effects to two grades in §1.2. Section 7, open point 3, asks
how to grade returners and what would index a label. The
[public notice](../../../NOTICES/KrishnaswamiSSA/README.md) identifies
the source revision and permissions. The syntax, translations, models
and their ungraded equations are Krishnaswami’s. The grading design,
proofs and counterexamples here are new Silmaril work.

**Index the open computation with both interfaces fixed.** A direct
computation in Γ returning A is bounded in K_d(Γ, A). In a label stoup
L, a handler of type N accepts a payload of type |N| and transfers
control to |L|. Bound it in K_l(Γ × |N|, |L|). A region needs only
K_l(Γ, |L|). This describes the cost of running the handler,
including any feedback. The identity handler costs ⊥. Substituting a
handler adds its bound by join. Two handlers at the same interfaces can
have different effects.

## Structural bounds

Import [Silmaril.SSA.GradedIteration.Thms](../../../Silmaril/SSA/GradedIteration/Thms.lean).
Names below are relative to `SSA.GradedIteration`.

* `Grades S G` assigns bounds to effectful instructions and takes an
  extensive, monotone, idempotent loop closure c on a join semilattice
  with bottom. A judgment at q means the computed bound is ≤ q.
  Subsumption is transitivity. `withLoop δ` gives c(a) = a ⊔ δ.
* `Grades.direct` and `Grades.control` operate on the original typed
  terms. The direct loop costs a ⊔ c(b) for initializer a and body b.
  Label feedback costs c(b) ⊔ s for body b and external handler s.
  Joining bounds does not exchange the order of computations.
  `iter_iff` and `fix_iff` recover the common-bound rule when c(q) = q.
* `direct_subst` and `control_subst` preserve the computed grade under
  pure substitution. `control_ssubst` bounds stoup substitution.
  `direct_D` gives equality under direct translation. `control_C`
  bounds CPS by the join with the continuation. An abort can discard
  the continuation, so this direction uses an inequality.
* `boolean_direct` and `boolean_control` characterize native syntactic
  purity. At general grades, the converse from bottom to syntactic
  purity requires c(⊥) ≠ ⊥ and nonbottom instruction costs.
  The native purity requirements on variables, substitution and
  uniformity stay in force.

## Semantics and open loops

A `Filtration K c` assigns increasing classes of arrows to grades in
the ambient indexed Elgot Freyd model. Each class contains the pure
maps and is closed under reindexing, bind and case. At c(q) = q it must
also contain the iterates of its bodies. `Filtration.iterate` derives
the bound c(q) at every grade. `fiber` constructs an indexed Freyd
category at q. `closedFiber` constructs an indexed Elgot Freyd category
at a closed q, inheriting the fixpoint, naturality, codiagonal and
pure-map uniformity laws. `continuations_iff` characterizes membership
by sequencing with all graded continuations.

Given bounds on the interpreted instructions, `Grades.direct_sound`,
`label_sound`, `region_sound` and `continuation_sound` prove the
structural estimates. `embedded_direct`, `embedded_label` and
`embedded_region` transport them to the two EEC† fragments (§§3–5).
The two filtrations and instruction interpretations can differ.

For returner stoups use `Filtration.forms`, a bijection with graded
Kleisli arrows. For label stoups use the same construction in the
dual model. Its inverse uses Krishnaswami’s `Model.ofK`.
`form_reidx`, `form_id`, `form_comp` and `form_it` give the bounds
under context change, identity, composition and iteration.
`Open.iter`, `iter_from` and `fix` apply to native EEC† terms once
the component bounds are known. For an arbitrary stoup, `iter_at`
and `fix_at` take a map into the stoup from the unit or an ambient
label and a bound for the resulting composite.

## What the relational model decides

In `Outcomes`, a grade consists of two permissions.

| Empty exit set permitted | Multiple exits permitted | Computations |
| --- | --- | --- |
| no | no | total functions |
| yes | no | partial functions |
| no | yes | total relations |
| yes | yes | arbitrary relations |

`filtration` uses Krishnaswami’s finite-run relation. `direct` and
`label` transport it to his relational EEC† model. `directResults`
and `labelHandlers` identify the bounded arrows with Γ → Result q A
and Γ → B → Result q A respectively. Here B is the accepted payload
and A is the ambient exit. These are representations in the value
category of types.

* `iter_bound_iff` proves that the least **uniform** iteration bound
  sets the first permission and keeps the second. A one-state loop
  with no exits forces the first. Two distinct immediate exits force
  preservation of the second. `iter_of_wellFounded` keeps the input
  grade if every back edge strictly decreases in a well-founded
  relation.
* `stoup_vs_backEdge` separates two native labels with unit payload
  and unit exit. The identity is total. The recursive handler
  `fix stoup (snd stoup)` has no finite exit.
* `no_object_representation` rules out replacing objects alone in
  the unrestricted relational computation category. For a total
  grade, unit payload and empty exit type, the handler space is
  empty. Every unrestricted computation hom contains the empty
  relation. No two objects can have that handler space as their hom.

The first permission concerns the absence of finite exits.
Nonemptiness gives **may** termination. A nondeterministic computation
can have a finite exit and an infinite run. The construction supplies
graded homs without requiring internal graded objects in an arbitrary
model. It gives structural inference for λ_iter and λ_lab and semantic
rules for EEC† loops. It does not give a new full higher-order graded
EEC† type system or infer bounds for an arbitrary EEC† stoup.

## Sources and checks

See Krishnaswami’s *ssa-v2*, `notes/lambda-iter-and-eec.md` §§1–5, 7 and
`notes/proofs.md` §§1, 3, 8.4–8.9. His sources include J.-E. Ghalayini’s
*Categorical Imperative Programming* (draft thesis), Ghalayini and
Krishnaswami’s [*The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347)
and Egger, Møgelberg and Simpson’s
[*Linear-use CPS translations in the Enriched Effect Calculus*](https://arxiv.org/abs/1209.4268).

```sh
lake --wfail build +Silmaril.SSA.GradedIteration.Thms
make check CHECK_TARGETS=+Silmaril.SSA.GradedIteration.Thms
lake env leanchecker --fresh Silmaril.SSA.GradedIteration.Thms
```
