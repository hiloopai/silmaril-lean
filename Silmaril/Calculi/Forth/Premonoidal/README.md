# Forth in premonoidal categories

[Project guide](../../../../docs/projects/forth/README.md) ·
[Stack typing](../Typed/README.md) ·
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

## Check the proofs

```sh
lake build --wfail +Silmaril.Calculi.Forth.Premonoidal.Examples.Thms
lake env leanchecker --fresh Silmaril.Calculi.Forth.Premonoidal.Examples.Thms
```
