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

## Exact bounds up to the program equations

A raw structural grade can decrease under an equation. For example,
`fix stoup (fst stoup)` exits immediately and is provably equal to
`stoup`. The former gets Boolean grade true, the latter false.
`Outcomes.control_not_invariant` and `direct_not_invariant` give
this counterexample in both native theories.

`Grades.directAt q a` asks whether a provably equal direct term
has structural grade ≤ q. `controlAt` does the same for labels
and regions. The equivalence relations are Krishnaswami’s full
`Eqv` and `LEqv`. The intermediate steps of an equational proof
may use higher grades.

* `Grades.termModel` filters the native `Syn.K` by bounded
  representatives of its one-variable quotient homs. It works for
  **every** choice of instruction costs and loop closure.
  `termModel_cost` proves the primitive bounds in this model.
  A witness for the denotation of an open term can be decoded by
  substituting the packed context and applying the pure result decoder.
  Both preserve its structural grade.
* `directAt_iff_termModel`, `labelAt_iff_termModel` and
  `regionAt_iff_termModel` show that this model detects exactly
  the admissible bounds. The corresponding `*_iff_models`
  theorems give equivalence with validity in every filtered
  universe-zero indexed Elgot Freyd model respecting the costs.
  This universe contains the term model. Soundness applies in
  arbitrary universes. The result classifies bounds modulo the
  equations. It provides no procedure to find a least representative
  or decide provable equality.
* `controlAt_iff_D` and `directAt_iff_C` give exact correspondence
  under direct translation and CPS with identity dispatch. The proof
  uses tabulation to recover labels, including products and the empty
  record. Substitution, `directAt_iter` and `controlAt_fix` work on
  these bounds. `boolean_directAt` and `boolean_controlAt`
  characterize equality to a pure term.
* `controlAt_arr` tests a handler by jumping to it with a fresh
  argument. `controlAt_prod` tests both projections. For the label
  contexts of `notes/ssa.md` §2.2, `controlAt_record` tests all
  components and `controlAt_restrict` tests exactly those selected
  by a renaming. An unused component can have a higher grade.

## Sharp bounds in the relational model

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
  relation. `iter_ranked` and `fix_ranked` specialize this argument
  to the native terms and join in the initializer or external handler.
* `stoup_vs_backEdge` separates two native labels with unit payload
  and unit exit. The identity is total. The recursive handler
  `fix stoup (snd stoup)` has no finite exit. `immediateAt` admits
  bottom at the immediate exit. For signatures without pure
  primitives, assign all effectful instructions the partial-function
  grade. Then `backEdgeAt_iff` shows that the self-loop admits
  precisely the grades permitting an empty exit set, even modulo all
  label equations.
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
`notes/proofs.md` §§1, 3, 6, 8.4–8.9, 9. His sources include J.-E. Ghalayini’s
*Categorical Imperative Programming* (draft thesis), Ghalayini and
Krishnaswami’s [*The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347)
and Egger, Møgelberg and Simpson’s
[*Linear-use CPS translations in the Enriched Effect Calculus*](https://arxiv.org/abs/1209.4268).

```sh
lake --wfail build +Silmaril.SSA.GradedIteration.Thms
make check CHECK_TARGETS=+Silmaril.SSA.GradedIteration.Thms
lake env leanchecker --fresh Silmaril.SSA.GradedIteration.Thms
```
