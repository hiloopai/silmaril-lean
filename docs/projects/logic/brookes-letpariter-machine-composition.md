# Multi-step SC LetParIter iteration

Import `Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Composition.Thms`
for iteration over arbitrary seed and body machines. The
[one-round interface][rounds] remains available.

## Control and observations

`Machine.iterateMachines` starts in the left summand of its control type.
The seed's steps retain their labels, and its return silently enters the
right summand at the body entry selected by the returned value. The right
summand stores both the feedback value and the current control of that body's
machine. A left body result terminates the iteration. A right body result
silently selects the entry for the next invocation. Body control types can
depend on the input value. [Machine definitions][machine]

All steps use the existing shared-store semantics. A dispatch is enabled at
any store, preserves it, and contributes an empty visible word. Component
steps carry their original labels, so a visible read or write still counts
when its input and output stores agree. `InfiniteRun.mapControl` reuses the
same stores and labels when embedding a component's infinite run.
`prefix_mapControl` proves equality of every raw prefix. The step lemmas
supply these embeddings during the seed and an active body invocation.
The existing parallel scheduler can interleave machine steps on this
shared store with unrestricted may scheduling and no fairness assumption.
A dispatch is still a scheduling point. The other branch can take a step
before the next body instruction.
[Machine theorems][machine-thms]

A finite number of silent dispatches delays steps without adding letters to
the raw word. An infinite succession of dispatches is itself an infinite
execution. The immediate-return regression has a body that returns feedback
at its entry and witnesses silent divergence with an empty visible prefix.
An execution with visible accesses can instead be productive or eventually
silent according to the existing predicates. The observers quantify over
single store-contiguous executions. [Regressions][regression]

## Finite theorem boundary

`Machine.completed_bind` projects sequencing to Brookes bind and
`Machine.completed_indexed` projects a selected machine family member to its
original behavior. Together these support value-dependent continuation
machines for recursive lowering. In finite paths a silent handoff contributes
an identity edge, just as a terminal control does. Closure absorbs this edge
by the Brookes unit law. The finite feedback proof uses induction on machine
paths and leastness of the existing `Behavior.iterate`. The resulting equality
covers all complete open words and results, including the closed singleton
observations. [Machine theorems][machine-thms]

`completed_denote_iterMachines` lifts the equality to the actual SC
`LetParIter.denote` for a typed `.iter`. Its premises give finite projection
equalities for the seed at the supplied environment and for the body at every
feedback value. Whole-syntax lowering and arbitrary machine parallel
projection are outside this interface. The projection theorem concerns finite
observations. Infinite observations come from the raw machine, including any
dispatches between calls. [Typed theorem][typed]

The regression body stores its feedback word with one thread and loads it
with the other. The returning variant exhibits a path that changes the
initial store and returns the new word. The feedback variant exhibits one
infinite run whose visible prefixes include both accesses, including when
the store stays the same. Both variants have independently constructed
machines and checked agreement with their typed finite denotations.
[Regressions][regression]

The concrete generated `Equiv.letEta` instance binds that productive loop
to its newest variable. Both endpoints have checked typed finite denotations.
Mutual observation inclusion checks the equation at every initial store for
that pair of machines, including productive prefix families and silent tails.
An infinite run on the sequenced side stays in the first phase because the
identity continuation is already terminal. The test covers this instance
of the rule. [Equation regression][equation]

## Checks

```sh
make check CHECK_TARGETS='+Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Composition.Thms +Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Composition.Axioms'
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/BrookesLetParIterMachineComposition.lean
```

The [audit][audit] checks the transitive dependencies of the finite
projection, raw step and prefix preservation, typed bridge, and regressions
against `propext`, `Classical.choice`, and `Quot.sound`.

[rounds]: brookes-letpariter-divergence.md
[machine]: ../../../Silmaril/Semantics/Brookes/Divergence/Composition/Defs.lean
[machine-thms]: ../../../Silmaril/Semantics/Brookes/Divergence/Composition/Thms.lean
[typed]: ../../../Silmaril/SSA/Isotope/BrookesLetParIter/Divergence/Composition/Thms.lean
[regression]: ../../../Silmaril/Proofs/SSA/Isotope/BrookesLetParIter/Divergence/Composition/Regression.lean
[equation]: ../../../Silmaril/Proofs/SSA/Isotope/BrookesLetParIter/Divergence/Composition/Equation.lean
[audit]: ../../../Silmaril/Proofs/SSA/Isotope/BrookesLetParIter/Divergence/Composition/Axioms.lean
