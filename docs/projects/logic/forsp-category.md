# Composing untyped Forsp programs

A Forsp command transforms an environment, stack and world. A successful
return supplies the entire input to the next command. A fault ends the
sequence and keeps the store at the point of failure. This is the interface
of the untyped program category. A value or a compiler exit can be read from
the resulting store using a separate calling convention.

## Which streams compose?

[Program](../../../Silmaril/Calculi/ForspCategory/Defs.lean) is a list of
core objects with a proof that the outer spine ends at an instruction
boundary. `Balanced` is the existing
[`ForspTyped.Partial.Boundary`](../../../Silmaril/Calculi/ForspTyped/Partial/Defs.lean).
A quote consumes its following object even when that object is the quote
symbol. A lone quote faults in isolation but can consume the first
instruction of an appended program. Hence unrestricted concatenation
cannot implement sequential composition. Nested objects can still contain
arbitrary code, improper tails, labels and closure environments.

`Program.skip` is empty and `f.seq g` appends the two streams in execution
order. `body` builds the unlabelled outer spine, preserving the objects
inside it. `start` enters the body in the given store with no saved frames.
No closure or primitive is inserted at the boundary.

## What the functor observes

[Sequencing and adequacy](../../../Silmaril/Calculi/ForspCategory/Thms.lean)
use the [least solution of the recursive call equations](forsp-typed.md).
`runs_append_iff` proves both directions for the independent
[core transition rules](../../../Silmaril/Calculi/Forsp/Spec.lean). A
finite run through a balanced prefix and **any** suffix either

- completes the prefix at some store and runs the suffix from that store, or
- faults in the prefix, with exactly the same fault and store.

This holds for every primitive relation, including dynamic force and compute,
partiality and branching. The inner return rules restore saved environments.
Top-level composition threads environment changes as well as the stack and
world. Transition counts are existential. Running the prefix alone incurs
a final transition that concatenation can omit.

[Programs and semantics](../../../Silmaril/Calculi/ForspCategory/Category/Defs.lean)
give a one-object category with actual programs as arrows. For each choice of
rules and primitive relation, `semantics` maps into Mathlib's `RelCat` on
`Except (Fault × Store) Store`. On live inputs its edges are exactly finite
terminal runs. On exceptional inputs its only edge is the identity. Thus
ordinary relational composition short-circuits faults.
[SemanticPrograms](../../../Silmaril/Calculi/ForspCategory/Category/Thms.lean)
quotients by equality of this relation for **one** machine. The induced
functor is faithful.

This is finite **may** semantics. An unanswered primitive and an infinite
path contribute no finite outcome. Either can coexist with success and
failure. Equality forgets costs, primitive traces and the presence of
nonterminating branches. The core has no jump exit. A compiler that represents
a jump by a tag and payload in a successful store must implement the branch
in its target code. A view can expose that tag, but cannot change which
instructions run.

## Signatures, observations and valid equations

All names below are in `Silmaril.Calculi.ForspCategory`.

| Import | Purpose |
| --- | --- |
| [Alphabet.Thms](../../../Silmaril/Calculi/ForspCategory/Alphabet/Thms.lean) | `Signature` fixes symbols, data, primitive indices and quote. A renaming injects symbols, preserves quote and maps data and primitive indices freely. It acts by the [core object map](../../../Silmaril/Calculi/ForspMaps/Thms.lean), including on quoted data and captured environments. |
| [Institution.Defs](../../../Silmaril/Calculi/ForspCategory/Institution/Defs.lean) | `institution` uses the shared [equation and refinement syntax](../../../Silmaril/Logic/Institution/Observational/Sentence.lean) and [room functors](../../../Silmaril/Logic/Institution/Morphism.lean). A model realizes public names in a concrete machine with a primitive specification and a view. Model categories are discrete. |
| [Institution.Thms](../../../Silmaril/Calculi/ForspCategory/Institution/Thms.lean) | `Model.behavior_iff_runs` connects observable input/output pairs to execution. `.le f g` says every pair for `f` is a pair for `g`. `.eq f g` asks for equality. Full-store equality is exactly equality of the corresponding semantic arrows. |
| [Validity.Thms](../../../Silmaril/Calculi/ForspCategory/Validity/Thms.lean) | `categories` maps signatures to program categories modulo equations valid in **every** model. Renaming descends to this quotient, and each model's semantics factors through it and commutes with reduct. |

Reduct precomposes the public name interpretation. The concrete alphabet,
private values, machine, allocator, primitive relation and view stay fixed.
In particular, a primitive can return code mentioning private names.
`Model.satisfaction` proves the satisfaction condition without assuming
that arbitrary replies have preimages in a smaller alphabet.

For a compiler, choose `View.input` to encode admissible arguments and
`View.output` to decode results, worlds and exits or check preservation
of a stack tail. `Model.concrete rules spec view` uses the identity
interpretation. Full equations and refinements imply their projected
versions. A single lossy view can fail to give a congruence. Universal
validity includes all full models, so both equations and refinements
compose. A compiler using a coarser quotient needs a separate proof of
compatibility with its calling convention.

## Effectful interpretations

`Programs.interpret` constructs a functor from an interpretation of commands
in any category, given the empty-command and sequencing laws. For a monadic
interpretation the target can be a Kleisli category. A separate route to
the institution is to prove that allowed returns of an open interaction
tree or observations of a monadic result agree with `denote_iff_runs`.
Then every view sees the same pairs. Lifting a richer semantics through a
finite-outcome quotient requires proving that it respects the quotient
equations.

## Check the examples

[The regressions](../../../Silmaril/Calculi/ForspCategory/Examples/Thms.lean)
identify literal and quoted data in the universal quotient, exhibit the
pending-quote counterexample, and follow a single branching request through
two nested returns, a changed fault store, an infinite path and an unanswered
request. They also exhibit a projected equation broken by a common suffix.

```sh
lake build --wfail +Silmaril.Calculi.ForspCategory.Examples.Thms
lake env leanchecker --fresh Silmaril.Calculi.ForspCategory.Examples.Thms
make check CHECK_TARGETS=+Silmaril.Calculi.ForspCategory.Examples.Thms
```
