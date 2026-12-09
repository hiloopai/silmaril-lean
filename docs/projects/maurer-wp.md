# Strict weakest preconditions and least Maurer models

A word can need just one transition of an instruction that is defined on many
states. Given a deterministic reference that satisfies a family of required executions,
`least` keeps exactly the required transitions. The result is least among
**all sufficient submodels of the reference**. With the additional constraint
that instructions must be enabled or disabled for all states at once, the
least enabling set is the union of the letters of the required words.

All names below are in `Silmaril.Semantics.MaurerWP`. The generic development
uses Lean's core library. The two bridges additionally import the
[total definitions](../../Silmaril/Semantics/MaurerMachine/Defs.lean) and
[partial execution laws](../../Silmaril/Semantics/MaurerUB/Thms.lean), respectively.

## Execution and guarantees

The [definitions](../../Silmaril/Semantics/MaurerWP/Defs.lean) fix an alphabet
`α` and a state type `σ`. A `Model α σ` maps each instruction and input state
to `some` successor or `none` for undefined behavior (UB). `run m w s` executes
the list in order. UB propagates through every suffix. It gives no guarantee
about a final state. There is no model of effects after UB, divergence or
nondeterministic choice.

`Submodel m n` means that **n refines m**. Each defined step of `m` must have
the identical successor in `n`. The [execution header](../../Silmaril/Semantics/MaurerWP/Thms.lean)
proves reflexivity, transitivity, antisymmetry, a bottom model and maximality
of total models. `Submodel.run` transports successful executions. The order is
explicit, so it does not affect other orders on functions or options.

`wp m w Q s` requires a successful run ending in a state satisfying `Q`.
By `wp_weakest`, a predicate guarantees definedness and the desired outcome
exactly when it implies this WP. Even `wp m w (fun _ => True) s` fails at UB.
The header also proves sequencing, the empty word, the excluded miracle,
conjunction, deterministic disjunction and monotonicity in both the
postcondition and the model. `submodel_iff_wp` recovers the transition order
from preservation of all strict WPs using single-step words and equality tests
on the final state.

## Leastness and feasibility

The [footprint definitions](../../Silmaril/Semantics/MaurerWP/Footprint/Defs.lean)
take a family `d : ι → Request α σ`. Each request has a word, a start and a
postcondition. For a single request use `ι = Unit`. For a word with precondition
`P`, index by `{s // P s}` and use each index's state as the start.

`Visits m w s a x` means that `w = p ++ a :: q` for some prefix and suffix,
with `run m p s = some x`. Thus `x` is the **input** to the instruction.
`footprint m d` takes the union of these pairs. `least m d` restricts `m`
to that union. On a failing run the first undefined pair is visited but stays
undefined. `least_run` preserves the result of every requested run, even then.

The [footprint header](../../Silmaril/Semantics/MaurerWP/Footprint/Thms.lean)
proves, for any `h : Submodel n m`,

```lean
Satisfies n d ↔ Satisfies m d ∧ Submodel (least m d) n
```

In particular, an infeasible reference has no sufficient submodel. Given
`sat : Satisfies m d`, `least_sufficient sat` packages membership in the
submodels, satisfaction and the lower bound. `least_defined` identifies the
domain exactly with the footprint. `least_eq_of_submodel` shows that extending
a feasible reference leaves the least model unchanged.

For necessity, split a successful candidate run at each instruction. Its
prefix success transfers to the reference, so determinism identifies the input
state and forces the candidate's transition there. For sufficiency, induction
on the word shows that agreement at all visited pairs reproduces the run.
The empty family and empty words require no transitions. An empty word still
requires its starting state to satisfy its postcondition.

`wp_restrict` adds the requirement that all visited pairs pass the guard.
`wp_mask` instead requires every letter in the word to be enabled.
`mask_satisfies` and `least_mask` characterize the least sufficient mask
when the reference is feasible. `least_below_mask` relates the two answers.

## Computing and testing the result

Arbitrary predicates and index types make `least` noncomputable in general.
`trace` enumerates the visited pairs. With executable steps and decidable
instruction and state equality, `finiteLeast m d indices` uses list membership
to guard the reference. `finiteLeast_eq` proves equality with `least` if the
list covers every index. It neither decides nor assumes feasibility.

The [worked proofs](../../Silmaril/Semantics/MaurerWP/Examples/Thms.lean)
use two overlapping counter runs and a Boolean round trip.

* `Examples.smallCounter_least` uses two increments from each of 0 and 1.
  The exact model enables increment only at 0, 1 and 2. Reset is always UB.
  The least whole-instruction mask still permits increment at 3.
* `Examples.no_least_roundTrip` rules out a least sufficient model without
  the reference bound. Identity and negation both take false back to false
  in two steps. A sufficient lower bound would need a defined first step
  compatible with both successors.

## Maurer interfaces

The [total bridge](../../Silmaril/Semantics/MaurerWP/Bridge/Thms.lean) proves that
`total C.step` for a four-tuple computer and `total H.step` for a six-tuple
machine reproduce their respective word executions. `computer_satisfies_iff`
and `machine_satisfies_iff` let clients check feasibility using the core
`run`, then check inclusion of the least model in a candidate.

A partial model on `H.A` can distinguish action names for the same operation.
When those names must share a partial operation, use `liftOps H m`.
`op_satisfies_iff` minimizes in the operation alphabet by translating each
word with `H.op`. `least_liftOps` gives the inclusion from the least action
model to the lifted least operation model. Partial restrictions keep the
alphabet fixed and need not themselves be four- or six-tuples with total
operations.

The [partial bridge](../../Silmaril/Semantics/MaurerWP/Partial/Thms.lean) uses
`MaurerUB`'s bundled machines. `Partial.leastComputer` and
`Partial.leastMachine` change only the operation table.
`Partial.computer_least` and `Partial.machine_least` prove leastness below
the corresponding reference. `Partial.wp_operation_mask` tests the
operation denoted by each action. `Partial.machine_run` and
`Partial.machine_replies` preserve both observations on the requested words,
including failure. A successful submodel takes the same path and reads each
reply at the same post-state. A failed run has no strict reply list.

For requirements that also constrain replies, use `Partial.SatisfiesWithReplies`
with a predicate on the request index, final state and list of Boolean replies.
`Partial.machine_least_with_replies` proves that the same operation table is
least when the reference meets the joint specification. All words are fixed
in advance. The results do not cover control flow that branches on a reply.

## Sources and checks

* E. W. Dijkstra, [Guarded commands, non-determinacy and formal derivation
  of programs](https://www.cs.utexas.edu/~EWD/transcriptions/EWD04xx/EWD472.html),
  EWD472, §3.1. Properties 1–4 correspond to `wp_false`, `wp_mono`,
  `wp_and` and `wp_or`. SHA-256 of the HTML transcription
  `554aa6d57dad89affeebac2aa1dfe4ec03812e7b33c729a85d885562e4426aa50`.
* J. A. Bergstra and C. A. Middelburg, [On the Operating Unit Size of
  Load/Store Architectures](https://arxiv.org/abs/0711.0838v2), §3, pp. 5–6.
  The source specifies total operations and explains the named action
  interface. SHA-256 of the v2 PDF
  `1e101c483840c52566054acb49c44b9f97c61f008cd198fe684f669acd4de29b`.

The fixed-alphabet partial order and footprint construction are developed
here. To check all three roots and replay their dependencies with the pinned
toolchain, run

```sh
topic=Silmaril.Semantics.MaurerWP
make check CHECK_TARGETS="+$topic.Examples.Thms +$topic.Bridge.Thms +$topic.Partial.Thms"
lake env leanchecker --fresh "$topic.Examples.Thms"
lake env leanchecker --fresh "$topic.Bridge.Thms"
lake env leanchecker --fresh "$topic.Partial.Thms"
```
