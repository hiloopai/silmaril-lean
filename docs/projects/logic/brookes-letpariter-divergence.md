# Divergence observations for SC LetParIter iteration

Import `Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Thms` for the
[typed SC bridge][bridge]. It uses the same two-thread, one-cell, one-mutex world
as the [finite LetParIter model][finite]. The seed runs once. Each body call
returns a result on the left or supplies a new loop input on the right.

At this boundary each seed or body call has a `Round` presentation. A round
can offer a silent value, an atomic SC step with a value, or several choices.
The SC instruction presentation uses the existing `Concrete.Store.step`
relation. Identity is silent. Loads, stores, acquire and release are visible
when enabled, including successful atomics whose stores happen to agree.
Visible observations record input and output stores. They carry no opcode,
thread tag, or intermediate value.

## Observations and scheduling

The [machine][machine] has four observations relative to an initial store.

- A finite return has a final store and value. The finite projection first
  generates open words by inductive paths to a return, then applies Brookes
  stuttering and mumbling. Silent and terminal steps contribute identities to
  this finite projection. The singleton observation uses the existing
  `Behavior.completes`.
- A productive observation is the family of literal finite prefixes of a
  raw visible word. One infinite path must witness the entire family and
  contain visible steps beyond every bound. Prefixes grow by list-prefix
  order and `prefix_runs` checks store continuity after erasing silent steps.
- Silent divergence is a finite visible prefix with an infinite silent tail
  on the same path. The empty visible prefix is possible. Infinite paths
  thread one shared store through every step, with no open gaps or Brookes
  closure. The witness classification is
  `Machine.InfiniteRun.productive_or_eventually_silent`.
- No behavior means no closed finite return and no infinite path. A blocked
  acquire in isolation is an instance. Finite stuck prefixes have no
  separate observation.

Parallel takes one enabled branch step at a time. A finished branch has no
further steps and its value waits for a partner. A pair requires a finite
return path in each branch. This is a may-scheduling model. A schedule can
starve an enabled branch and there is no fairness or must-termination
condition. Different runs of one nondeterministic machine can yield different
kinds of observation.

## May refinement and interchange

Write `p ≤ q` when every observation of `p` is also an observation of `q`.
An implementation refines a specification by sitting below it. Lean's
`Machine.ObservationsLE` compares pointed machines of the same result type.
It includes complete open word and result observations, complete productive
prefix families at each initial store, and visible prefixes with silent tails
at each initial store. List-prefix order describes growth within one run.
The refinement relation compares sets of whole observations. `NoBehavior`
expresses absence, so it passes in the opposite direction, from the upper
machine to the lower one.

`Machine.ObservationsLE.completed_le` preserves this orientation under the
finite projection. Its codomain order is the existing Brookes inclusion
order on accepted open words and results. The singleton closed observations
inherit that inclusion. Both diverging loop regressions project to finite
bottom.

The [ordered Freyd guide][ordered-freyd] describes structural `χ` in the
inclusion poset of finite trace languages. With concatenation `·` and shuffle
`∥`, it is a morphism between two language objects.

```text
χ : (A ∥ B) · (C ∥ D) ⊆ (A · C) ∥ (B · D)
```

The ordered arrow contract `lax_comp` compares two computations in the same
hom preorder. With left-to-right composition, the staged arrow
`P(f,g) ; P(h,k)` lies below the independent arrow `P(f ; h,g ; k)`.
Both have the same tensor input and output. [Ordered arrow contract][ordered-freyd]

`Behavior.interchange_inclusion` checks this direction for finite Brookes
behaviors with value-dependent continuations. The reverse fails on a closed
singleton observation by `Behavior.shared_store_interchange_strict`. The
interchange evidence is for the finite model. An interchange comparison on
productive and silent observations remains open.
[Finite Brookes interchange][finite-interchange]

## Finite agreement and scope

`Machine.completed_iterate` proves that the independently generated finite
paths, after closure, give the old `Behavior.iterate` with the projected seed
and body. The proof uses induction on paths in one direction and leastness
of the old finite iterator in the other. `completed_denote_iter` transfers
the equality to the actual `LetParIter.denote` clause for a typed `.iter`,
when the round projections agree with the denotations of its seed and body at
the supplied environment. The equality covers every complete open word and
result at that interface, hence also singleton store observations.

`Machine.completed_parallel` proves that the finite projection of scheduled
parallel agrees with `Behavior.parallel` on the two projections. In a pair
return, the scheduler emits one terminal identity. The shuffle of branch
words has one terminal identity per branch. Mumbling combines two copies
at the joint return, and stuttering inserts the identity of an already
returned branch when replaying a shuffle. This gives equality of complete
open words and ordered results for arbitrary branch machines.
`completed_denote_par` transfers it to `.par` at an exact typing derivation
when both branch projections agree at the same environment.

`Machine.parallel_assoc_infinite` rebrackets three scheduler controls and
preserves their full label and store sequences. Productive prefix families
and silent divergence therefore agree under this scheduler reassociation,
including runs that starve an enabled branch. The typed `assoc` equation
also reconstructs the tuple after return. A whole-syntax interpretation
and a soundness proof for the generated equations remain open.

Round presentations are supplied at the semantic boundary. A body that takes
several primitive steps per call generally needs richer control than a
single round.

The [regressions][regression] check a typed load loop with arbitrarily many
visible reads, a typed pure feedback loop with an empty visible prefix,
a writer that finishes while the loop reads the new store forever, and
absence of a paired return in both models for that typed parallel term. The
load loop and the pure feedback loop have equal finite denotations and
different productive observations. The returning-load example has a paired
completion where the load sees the old word before the write. A held mutex
supplies the blocked-acquire case.

## Checks

```sh
make check CHECK_TARGETS='+Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Thms +Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Axioms'
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/BrookesLetParIterDivergence.lean
```

The [axiom audit][audit] checks transitive dependencies of the bridge,
machine theorems and regressions against `propext`, `Classical.choice`
and `Quot.sound`.

[bridge]: ../../../Silmaril/SSA/Isotope/BrookesLetParIter/Divergence/Thms.lean
[finite]: brookes-letpariter.md
[finite-interchange]: sc-brookes-iteration.md#closed-observations-and-interchange
[machine]: ../../../Silmaril/Semantics/Brookes/Divergence/Defs.lean
[ordered-freyd]: letpariter-ordered-freyd.md
[regression]: ../../../Silmaril/Proofs/SSA/Isotope/BrookesLetParIter/Divergence/Regression.lean
[audit]: ../../../Silmaril/Proofs/SSA/Isotope/BrookesLetParIter/Divergence/Axioms.lean
