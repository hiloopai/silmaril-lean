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

## Recursive programs and open effects

An [`OpenSystem`](Open/Defs.lean) pairs an existing
[`Institution.System`](../Institution/Observed/Defs.lean) with a checked
dictionary, primitive profiles and a [reply policy](../Typed/Open/Defs.lean).
On an input stack of the declared shape in a live world, every allowed
primitive reply must meet the policy. A success has the declared output
shape and a live world. A fault has a separate, shape-independent
postcondition on its tag and final store. The relation may admit several
replies or none.

The [relational functor](Open/Interpretation.lean) interprets a shape by the
subtype of legal replies. Its arrows restrict powerset iteration to those
subtypes. `closed` proves that this loses no intermediate or final result
from a legal input. The subtype inclusions give a natural transformation
into the erased interpretation. A fault input passes unchanged through
every arrow. This accounts for early exit when composing arrows.

[`adequacyIso`](Open/Thms.lean) identifies the operational and
denotational institutions naturally over all typed signature changes.
The operational side observes independent `Effects.Exec` runs from live,
well-shaped stores and retains **every** terminal reply, including on
failure. The denotational side observes the whole typed relation, including
fault inputs. Those extra inputs behave uniformly. Thus equations coincide
with equality of arrows and refinements with relation inclusion. Both
are preserved by sequencing. `erased_iff` uses the same input restriction
in the untyped comparison.

### What can an observation distinguish?

| Observation | What is recorded |
| --- | --- |
| `operational`, `returns` | Input store and possible finite replies. A fault includes its final stack and world. |
| `paths`, `treePaths` | Finite replies plus separate markers for possible blocking and divergence. Several kinds of path may coexist. |
| `traces` | Finite traces of the weak open tree from legal initial replies, including requests and arbitrary reply continuations. |

[Path and trace laws](Open/Paths.lean) identify the first two machine
observations with their tree counterparts. Open trace equality is
equivalent to agreement on legal inputs under **all** lawful complete
Elgot handlers in a universe containing the request tree. These handlers
can supply replies outside the contract. Trace equality implies path
equality. Trace inclusion implies finite-reply inclusion. Enabling
excludes blocking, and finite expansion excludes divergence. With both,
at least one terminal reply exists and path and finite-reply satisfaction
coincide.

For a handler into `Type → Type v`, `observed_handled` characterizes
every possible reply as the erasure of a typed relational result when
an iteration-preserving observation agrees on primitives.
`observed_tree` instantiates this law with the open request monad
and powerset fold. Here the handler can admit faults on typed inputs
under the specified policy.

### Ordinary monads and the reference machine

* [Finite folds](Open/Finite.lean) require a lawful ordinary monad and
  exact support for pure and bind, matching the primitive relation.
  `finiteIso` compares the structural powerset fold with the recursive
  institution restricted to finite syntax. `ordinaryToGeneral` includes
  the independently interpreted finite language in the general one.
* [Stateful prefix models](Open/Prefix.lean) lower typed results to raw
  successes, retaining the world. With primitive agreement and exact
  support, `prefix_iff` compares their possible replies with the
  recursive relation. `OpenSystem.encoded_coherent` derives coherence
  from agreement for any lawful ordinary monad, including one with a
  larger result universe. This encoding excludes Forth faults on typed
  primitive inputs.
* [`Dialect.liftInstitution`](Open/Lift/Thms.lean) conservatively embeds
  the pure machine with a trivial world and a fault-free policy.

The [examples](Open/Examples.lean) use the same public equation and
dictionary throughout. With pure duplication the two sides agree even
on paths, while the open trace sees a request on only one side. Metered
duplication blocks at zero credit and consumes one credit on success.
A faulting implementation clears the stack, increments the world and
skips the branch. In that model even refinement by the literal fails.

## Closed recursive prefix models

[`Recursive`](Recursive/Defs.lean) bundles a checked dictionary and
a raw handler realizing the typed prefix operations at every legal
instantiation. It uses the [premonoidal interpreter](../Premonoidal/Recursive/Adequacy/Solution.lean)
to solve recursive calls with saved continuations. For a lawful
complete Elgot base monad, `semantics` is a functor on general typed
programs. Its arrows are independent of the program and dictionary
certificates. `extends_finite` identifies restriction along
`generalize` with the finite prefix functor.

* [Computations](Recursive/Thms.lean). Lowering a typed arrow gives the
  raw Forth computation on well-shaped inputs. `comparisonIso` works
  for any common view. Observing the complete computation detects
  equality of arrows. The concrete Kleisli category uses a base monad
  `Type → Type`. `fold_mapped` allows an iteration-preserving change
  of effects into `Type → Type v` before handling the open tree.
* [Possible replies](Recursive/Observed.lean). An iteration-preserving
  map to the powerset monad determines a primitive relation.
  `toOpen` forgets the implementation and preserves and reflects
  satisfaction under independent `Effects.Exec`. The world is retained.
  This morphism covers fault-free prefix implementations. General
  open systems can admit faults or violate locality.
* [Framing](Recursive/Frame.lean). Equations and refinements of possible
  replies survive any suffix, even if the observation of effects is
  non-injective. The converse holds if the suffix shape has an inhabitant.
  Otherwise the framed statement may have no legal inputs. These laws
  concern full possible replies, not arbitrary projections.

The [recursive poll](Recursive/Examples/Thms.lean) agrees with its
one-step unfolding under every view. The caller pushes a marker after
the loop. Removing the poll produces the same stack but leaves the
counter unchanged, so refinement fails at counter value one. The
disagreement persists above any inhabited suffix.

## Projections and exact encodings

A [view](Projection/Defs.lean) is a relation from full observations to
visible results. It can depend on the concrete target and both stack
shapes. `Observation.project` allows a result to have zero, one or
several images. A fixed view preserves equations and refinements.
`Erasure.projected_sat_iff` uses the identical legal-input guard
**before** the untyped projection. Once a world is hidden, its
invariant may no longer be testable.

Two [compiler laws](Projection/Thms.lean) give stronger conclusions.

* `Model.sat_map_iff` requires an exact image for every typed arrow at
  the given endpoints and injectivity on a set covering their reachable
  observations. The compiler can use the typing evidence. A uniform
  encoding of this kind gives `Observation.encodingIso`.
* `Erasure.compiled_iff` applies the untyped compiler theorem to all raw
  code at the specified guard and view. [`Dialect.named_iff`](Projection/Named.lean)
  uses the existing compiler that replaces primitives and branches with
  dictionary calls. Its target is observed on the same legal inputs.
  No typing or termination of the target dictionary is asserted.

For open systems, [`projectedIso`](Projection/Open/Thms.lean) compares
each projected execution with the same view of the typed relational
functor. Only successful **inputs** of the relation represent live
stores. Fault **outputs** remain available to the view. `stackOnly`
retains input and success stacks or the fault tag, hiding both worlds
and the faulting stack. With all worlds live, it is exactly the untyped
stack-only view restricted to inputs of the required shape. It recovers
the legacy interface on lifted machines. It reflects full satisfaction
if there is at most one live world and at most one allowed faulting
store per tag.

The [examples](Projection/Examples/Thms.lean) distinguish two cases.
In the aborting model the policy determines the hidden data. In the
countdown model the poll and a literal become equal on stacks alone.
Appending the same counter-reading primitive distinguishes them again.
Thus a projected equation need not be stable under sequencing.

## Verification

The example root imports the pure, open, recursive and projection examples.

```sh
root=Silmaril.Calculi.Forth.TypedInstitution.Projection.Examples.Thms
make check CHECK_TARGETS=+"$root"
lake env leanchecker --fresh "$root"
```
