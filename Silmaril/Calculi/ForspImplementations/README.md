# Forsp implementations and their observable semantics

Two implementations may use different environments and stacks and still
execute the same language. They may also have different symbol, data,
primitive and world types. This topic gives a category for comparing
their **observable** behavior, and an interpretation into models of the
[core transition relation](../Forsp/Spec.lean).

All public names live under `Silmaril.Calculi.Forsp`.

| Import under `Silmaril.Calculi.ForspImplementations` | Contents |
| --- | --- |
| [Defs](Defs.lean) | Executable bundles, relational models and the data of a morphism |
| [Refinement](Refinement.lean) | List and array realizations, adequacy, composition and transport |
| [Thms](Thms.lean) | Mathlib categories, functors, natural transformations and a natural isomorphism |
| [Examples](Examples.lean) | A composite change of alphabet and storage, and a branching primitive |

Only the last two imports use Mathlib. The [machine](../Forsp/Machine.lean)
and the first two imports use Lean's standard library.

## Objects and arrows

- `Implementation` stores the six `Carriers` types, symbol equality,
  storage operations, rules and a total handler. Its `dispatch` and
  `run` call the core machine. `execute` loads a list configuration,
  runs on the concrete backend and projects the result to a list view.
  No laws are needed to call these functions.
- `LawfulImplementation` adds the core storage laws and a portable
  handler agreeing on every action and returned store view.
  `portable_unique` proves that the concrete handler determines the
  portable one. `adapted` builds a realization on any lawful backend.
- `Model` has a primitive **relation**. A request can lack a reply
  or offer several. `Model.Hom A B` uses a [Forsp map](../ForspMaps/README.md)
  respecting symbol equality, quote and allocation. Source replies
  must be preserved, and *every* target reply at a mapped input must
  have a source witness. No surjectivity on target configurations
  or injectivity on source results is required.

Implementation arrows are model arrows between the graphs of the
portable handlers. To construct one, use `LawfulImplementation.homOfMap`
with proofs of `Map.Respects` and `Map.Commutes`. Conversely,
`LawfulImplementation.commutes` recovers the handler equation from
the arrow. Composition `f ≫ g` acts by `g.map.comp f.map`.

## What execution preserves

`LawfulImplementation.interpretation` sends an implementation to its
portable graph model. It is fully faithful by the choice of hom-sets.
`storageIso` is a natural isomorphism from the identity functor to
`onLists`, which replaces each backend by a list realization. This
does not require a bijection on hidden storage. In particular,
`view (load x) = x` suffices even if reloading a view discards caches.

For a model, `configurations`, `dispatches`, `results` and `outcomes`
are functors to types. The last takes a set of results to its direct
image. The following operations are natural in the model.

- `openStep` exposes a local transition or a pending primitive request.
- `runs n` gives all results in exactly `n` transitions.
- `within n` allows a terminal result to use fewer transitions.

Thus changing the model before executing gives exactly the image of
the original outcomes, even when source outcomes coincide after
mapping. Morphisms also preserve and reflect stuckness and the
existence of a consistent infinite execution.

For a lawful implementation, `within_singleton` identifies the
interpreted budgeted result set with the singleton containing the
concrete `execution n`. `run_map` works on arbitrary concrete inputs
whose views are related. Both include saved frames, errors and the
stores returned on failure.

`evolution n` resumes a live result and retains a terminal result.
Zero fuel is the identity. `evolution_add` and `execution_add` prove
equality of natural transformations, so budgets can be split across
an observable suspension and reload. Fuel counts core transitions.
These theorems impose no bound on handler or storage costs.

## Try it

In the first example, `compile` extends the source language and then
switches to arrays. Ten transitions enter a lexical call. Six more
restore the caller and finish with stack `[17, 4]` and world
`(42, false)`.

```lean
module
meta import Silmaril.Calculi.ForspImplementations.Examples
open Silmaril.Calculi.Forsp.Implementation.Examples
#eval resumed
```

In the second example, a primitive can force any value in a data type.
An empty type makes the request stuck. A surjection of data types
induces a model arrow. `forgetBit` identifies the two Boolean choices
and still preserves the entire set of outcomes at every budget.

Build from the repository root.

```sh
lake build --wfail +Silmaril.Calculi.ForspImplementations.Thms +Silmaril.Calculi.ForspImplementations.Examples
```

The interpretation here concerns implementations of the untyped core
and its operational models. It does not assume a particular effect
monad, tree representation, type system or observation of C pointers.

## Unbounded denotations

The optional [Elgot headers](Elgot/README.md) extend the same arrows to
unbounded configurations and stateful value computations. They prove
naturality in a fixed complete Elgot monad, projection from concrete
storage, and direct image for relational models. None of the four
imports above depends on these headers.
