# Forth in premonoidal categories

[Project guide](../../../../docs/projects/forth/README.md) ·
[Stack typing](../Typed/README.md) ·
[Open denotation](../Denotation/README.md) ·
[Machine](../Defs.lean) ·
[Category library](../../../Semantics/Categories/Thms.lean)

A primitive consumes a prefix of the data stack. Its arrow runs once,
with the deeper stack held fixed. Two successive primitives run in
source order, even if they use disjoint operands. The
[examples](Examples/Thms.lean) show why this matters. Incrementing
then doubling a shared counter starting at zero gives 2. The reverse
order gives 1. The two sequential tensors of the very same primitive
arrows differ, so the increment arrow is not central.

## Abstract interpretation

Import [Thms](Thms.lean). Names below are relative to
`Silmaril.Calculi.Forth.Premonoidal`. [Definitions](Defs.lean) use
the premonoidal and Freyd interfaces also used by
[Isotope SSA](../../../SSA/Isotope/LetIter/Categorical/Kleisli/Thms.lean).

* `Layout.tensor` interprets an empty stack by the tensor unit and
  a pushed cell by tensoring on the right. Thus a cut at prefix `i`
  represents `i ++ s` as `obj s ⊗ obj i`. Other layouts can supply
  their own cut and empty-stack isomorphisms.
* `Layout.frame` splits, left-whiskers the arrow by the fixed suffix
  object and rejoins. It preserves identity and composition for any
  cut isomorphisms. No symmetry or interchange is needed.
* Copying and disposal use products and the terminal unit in a
  cartesian **value** category. Swapping uses a braiding. A strong
  premonoidal functor lifts these operations into computations.
  `frame_map_central` proves they still exchange with arbitrary
  effects when framed. Copying a result does not rerun its producer.
* `Model` assigns literal and primitive arrows and a test taking
  a singleton flag to a coproduct of two empty stacks.
  `Model.route` uses left distributivity over binary coproducts.
  `whisker_desc` and `branch_comp` justify passing a frame or a
  common continuation to the chosen arm.

`Model.denote` folds an actual `Typed.Finite` expansion. Named calls
use dictionary lookups certified by the expansion. `Model.code`
instead interprets `Typed.HasType` with open arrows for declared names.
Both interpretations respect sequencing. An open assignment alone
does not solve recursive dictionary equations. These meanings are
indexed by derivations. Incompatible interpretations of overlapping
primitive profiles could distinguish derivations of the same code.

## Ordinary monads and machine results

[Concrete.agreement](Kleisli/Thms.lean) identifies the categorical
fold on `Typed.Stack` with `Typed.Finite.denote` for any lawful monad
on small types. A [prefix handler](Kleisli/Defs.lean) receives exactly
the operands of the chosen primitive profile. `Concrete.handler`
restores the extra cells on each result. Failure in the monad need
not return a stack.

[Concrete.frame_agreement](Kleisli/Framing.lean) identifies framing
the **derivation** with framing its **arrow**. It uses the actual
[list cuts](Stack/Thms.lean), which agree across nested prefixes.
Arbitrary unrelated cut isomorphisms in a custom layout need not
have that coherence. A handler of the whole typed stack can also
overwrite a cell of the correct sort, as `clobber_changes_frame`
demonstrates. Shape safety alone does not justify prefix locality.

[The structural maps](Kleisli/Structural.lean) agree with
`StackOp.dup`, `drop` and `swap` above every well-shaped suffix.
For the identity monad, `Concrete.eval_iff` and `run_iff` compare the
categorical arrow to the independent continuation machine in both
directions. Only the primitive implementation must match the framed
handler on well-shaped inputs. The certificate covers both arms and
every reachable lookup. The result excludes faults and guarantees
some sufficient fuel, without specifying a cost. Unused dictionary
entries may be recursive. The guarantee does not cover arbitrary
inputs or inherently partial effects.

## Recursive dictionaries

[Recursive.closed](Recursive/Defs.lean) constructs an arrow from a
`Typed.HasType` derivation and a `Bodies` table. The table contains
actual dictionary lookups and derivations at the declared prefixes.
`bodies` can choose such a table from `Typed.DictTyped`. No ranks,
expansion bounds or restrictions on mutual or non-tail calls are
needed.

For a fixed result shape, a control point records the current typed
block and all typed return blocks. Its summand contains the values
of the current input stack. Each compiled row does one of the following.

* Run a literal or a framed primitive, then jump to the remaining code.
* Save the continuation and jump to the typed body at the call's tail.
* Consume a flag and select a named call with the continuation saved.
* Return to a saved block or finish with the current stack.

A coproduct over those control points assembles the rows into
`body : X ⟶ result ⨿ X`. This coproduct can be infinite even with
a finite dictionary. An abstract interpretation must supply it and
an iterator. [The Elgot fixpoint law](Recursive/Thms.lean) gives
`unfold_at` at every address. Strong Elgot Freyd strength gives
`frame_closed` for an external frame. We do not infer uniqueness
from the fixpoint equation or assume every category has this
coproduct. [The Kleisli realization](Recursive/Kleisli/Thms.lean)
constructs the coproduct as a dependent sum and identifies the
categorical iterator with the chosen monadic iterator.

### Stack and world observations

[Recursive.Realizes](Recursive/Adequacy/Defs.lean) compares just the
raw and typed primitive handlers. On well-shaped inputs the raw
handler must agree with the prefix operation in `StateT W m`, with
the suffix restored. Each returned value must be an `ok` reply.
Effects such as nondeterministic choice, state changes, and absence
of a result are allowed. The base monad `m : Type → Type` must be a
lawful complete Elgot monad for the comparison.

[The adequacy theorems](Recursive/Adequacy/Thms.lean) give the
following conclusions.

* `code_frame` and `code_eq` identify the open Forth denotation with
  the typed arrow's result in the base monad, retaining the world and
  the entire stack. Erasing a typed control point commutes with a
  single [open machine step](../Effects/Defs.lean). Elgot transfer
  then gives the result for unbounded iteration.
* `fold_tree_eq` gives the same equality for the handled interaction
  tree. It concerns the chosen handler. The unhandled tree exposes a
  store with every request, including any suffix.
* In the powerset model, `exec_iff` and `tree_iff` characterize
  exactly the [finite machine executions](../Effects/Spec.lean) and
  tree returns. `observed_iff` transfers this characterization along
  monad morphisms to the powerset that preserve iteration and agree
  on primitives. An empty set of finite results cannot distinguish
  blocking from divergence.
* `coherent` makes the closed arrow independent of the chosen
  signatures and typing witnesses at fixed code and endpoints.
  `meaning_frame` compares actual syntactic framing with whiskering
  even when the control spaces differ.

[The dictionary equations](Recursive/Adequacy/Solution.lean) connect
the interpretations. `names_solution` gives the simultaneous
equations on minimal prefixes. `meaning_code` identifies the closed
arrow with the open fold at that assignment. `meaning_seq` gives
composition and `meaning_finite` agrees with any finite expansion at
the same endpoints. These equalities use a common primitive
realization. `finite_code` also applies without a global typed
dictionary.

[Recursive examples](Recursive/Examples/Thms.lean) reuse the shared
poll dictionary with a counter in the world. For every starting
counter, execution reaches zero and runs the caller's pending literal
above the original suffix. A silent self-call has no finite result.
The original poll channel admits an explicit fault, so no
success-typed prefix implementation can realize that channel. For
terminal faults with their stores, use the open denotation directly.

### Which dictionary solution?

For a fixed model and table of typed bodies, [`Recursive.expand`](Recursive/Solutions/Defs.lean)
unfolds every name once. It interprets calls inside the body using
the given assignment `ρ`. The equations `Solves M b ρ` say that the
unfolding gives back `ρ`. The [self-call example](Recursive/Solutions/Examples/Thms.lean)
shows that **every** assignment can satisfy these equations. Returning
the input immediately and returning no result are distinct solutions.

* [Arbitrary solutions](Recursive/Solutions/Thms.lean). `FrameLaws`
  requires only compatibility of successive prefix cuts, literal
  pushes and branch routing with framing. It gives a frame rule
  for the entire open interpretation, regardless of the assignment.
  Composing the open meanings of saved blocks then turns any dictionary
  solution into a fixpoint of the compiled control body. If that
  body has a unique fixpoint, the open and closed arrows agree.
* [Chosen solution](Recursive/Solutions/Kleisli.lean). The concrete
  stack model satisfies the frame laws in every lawful small monad.
  The primitive contract `Realizes` is exactly
  [`Typed.Open.Encodes`](../Typed/Interpretation/Defs.lean) applied
  to the prefix handler. For a lawful complete Elgot target this
  contract gives `names_solve` and `calls_eq_lower` at each call
  profile. The solution is canonical **relative to the chosen
  iterator**. The Elgot equations supply no order on results.
* [Least solution](Recursive/Solutions/Powerset/Thms.lean). In
  `StateT W SetM`, order assignments by inclusion of final
  stack/world pairs at every legal input. Unfolding is monotone.
  An assignment is pre-fixed if it contains its unfolding.
  `meaning_below` and `names_below` bound the iterator's results
  by every pre-fixed assignment, without assuming realization.
  The proof follows finite powerset runs, including saved returns.
  With realization, `names_least` also proves the fixed-point
  equation. For a realized relation, `exec_iff_all_solutions`
  characterizes finite machine replies as exactly those allowed by
  **every** solution. The self-call has no such reply. Every pre-fixed
  assignment for the countdown admits the marker above its original
  suffix with final counter zero.

### Larger targets

[SmallModel](Recursive/Solutions/SmallModel/Thms.lean) applies to a
lawful complete Elgot monad `m : Type → Type v` when `m X` has an
equivalent small representation for every small `X`. The equivalence
transports pure, bind and the chosen iterator. `realizes_iff` tests
the primitive contract in the original carrier. `code_eq_open` and
`calls_eq_open` give equality there after decoding the typed arrows.

The [Forth event tree](../Denotation/Tree/Thms.lean) satisfies this
size condition. [`poll_tree`](Recursive/Solutions/Examples/Thms.lean)
compares entire weak trees. Its handler emits the counter, uses the
reply to determine whether to recurse and increments the counter.
Empty or error replies to that query mean false. The handler emits no
suffix and always constructs an `ok` result when the query returns.
The raw request handler, which exposes the full store and admits
fault replies, has no such locality or success guarantee.

## Check the proofs

```sh
lake build --wfail +Silmaril.Calculi.Forth.Premonoidal.Examples.Thms
lake env leanchecker --fresh Silmaril.Calculi.Forth.Premonoidal.Examples.Thms
lake build --wfail +Silmaril.Calculi.Forth.Premonoidal.Recursive.Solutions.Examples.Thms
lake env leanchecker --fresh Silmaril.Calculi.Forth.Premonoidal.Recursive.Solutions.Examples.Thms
```
