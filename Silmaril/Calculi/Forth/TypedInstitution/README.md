# Institutions for typed Forth

The objects are top-first stack shapes. Arrows are lists of Forth words
certified to transform one shape into another. Equations and refinements
compare **parallel** arrows. For example, duplicating a flag and branching
to the same word on either outcome can be equivalent to pushing a literal.
On an empty stack the duplicate underflows. The
[worked example](Examples/Thms.lean) proves both claims about the same
machine and code.

See the [Forth project](../../../../docs/projects/forth/README.md),
[typing rules](../Typed/README.md) and [untyped institution](../Institution/README.md).
Names below are relative to `Silmaril.Calculi.Forth.TypedInstitution`.

## Syntax and models

* [Signature and arrows](Programs/Defs.lean). Fix the sort alphabet `T`.
  A signature has a word alphabet, cell and primitive specification, call
  declarations and any exposed dictionary bodies. A signature map preserves
  cell membership, literal sorts, allowed flags, primitive and call effects,
  and known bodies after renaming. New names, profiles and bodies may be added.
* [Program categories](Programs/Thms.lean). The general fragment requires
  `HasType`. The finite fragment additionally requires `Finite` for the
  exposed dictionary. Two derivations of the same code at the same endpoints
  give one arrow. Composition concatenates code in execution order.
  `erasure` and `inclusion` are natural and faithful.
* [Institution](Thms.lean). A model realizes the public signature in a
  concrete target. Reduct precomposes the realization and retains the target,
  including private dictionary entries. Model categories are discrete.
  `Model.satisfaction` equates truth after translation with truth in the
  reduct. Equations use equality of behavior sets and refinement uses
  left-to-right inclusion. `Observation.ofFunctor` observes any categorical
  interpretation. An arbitrary view need not respect composition.

## Two changes of language

[Erasure](Erasure/Thms.lean) relates the typed and untyped institutions.
`toRaw` forgets the two endpoints while keeping type-preserving realizations.
`restrictModels` connects the unrestricted untyped family over the same
signature base to this restricted family. An arbitrary untyped name map
need not preserve typing. For input-restricted comparisons,
`guarded_sat_iff` uses the same input predicate on the erased sentence.
Unrestricted satisfaction implies restricted satisfaction. The converse
fails in the flag example.

`Observation.toGeneral` includes finite assertions in the general language.
A public dictionary can be ranked even when the concrete target also has
recursive private words. [`expandableIso`](Finite/Thms.lean) gives a
natural isomorphism on any diagram where each typed public arrow admits
a finite expansion. Dictionary typing and strictly decreasing call ranks
suffice. The example's self-call admits no finite expansion.

## Semantics

[Interpretation](Interpretation/Defs.lean) descends a categorical
`Typed.Finite.fold` to a functor if it respects identity and composition
and gives the same arrow for every expansion of a given code and endpoints.
This last law matters when a primitive accepts several profiles. The
`monadic` instance uses ordinary Kleisli composition without iteration.

[Dialect](Machine/Thms.lean) uses the reference machine, a typed dictionary
and a pure handler implementing every admitted primitive profile. Legal
inputs are **all target stacks** fitting the input shape. The observation
records the input, success stack or fault tag. `safe` excludes faults on
legal inputs even with recursive calls. Divergence contributes no pair,
so a diverging word refines empty code for this observation, while the
reverse inclusion fails. This is inclusion of finite outcomes.

For finite words, operational adequacy of the typed fold proves independence
of the chosen expansion. `adequacyIso` identifies the machine and
denotational institutions by identity maps on sentences and models.
Each legal input has a unique successful result.

## Premonoidal models

[Framing](Premonoidal/Defs.lean) appends a fixed shape to the right of
both endpoints. It is a faithful endofunctor for either fragment and
commutes with renaming. For a distributive premonoidal model,
`Categorical.interpretation` gives a finite program functor under
independence of the chosen expansion.

For [prefix handlers](Premonoidal/Thms.lean) over a lawful ordinary monad,
coherence of the ordinary fold suffices. `Target.eval_frame` identifies
right framing with semantic whiskering. `Target.comparisonIso` compares
the categorical and ordinary interpretations for any common view of
their Kleisli functions. This does not give a tensor on arbitrary raw
programs or imply that an arbitrary view respects framing.
[Shape-safe handlers can overwrite a suffix](../Premonoidal/Examples/Thms.lean).

[Pure prefix models](Premonoidal/Machine.lean) implementing the reference
primitives inherit coherence from operational adequacy. For their full
graphs, refinement forces equality of arrows and equations remain valid
after framing. `machine_iff` compares finite assertions with execution
under the same public name map. The
[duplication example](Premonoidal/Examples.lean) applies the rule to the
flag equation above with any suffix.

## Verification

```sh
make check CHECK_TARGETS=+Silmaril.Calculi.Forth.TypedInstitution.Premonoidal.Examples
lake env leanchecker --fresh Silmaril.Calculi.Forth.TypedInstitution.Premonoidal.Examples
```
