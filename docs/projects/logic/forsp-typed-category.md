# Categories of typed Forsp programs

A transformation can preserve a program's total function while changing
its allocation behaviour. It can also preserve everything a typed
continuation can observe while changing a hidden binding. The
[categories](../../../Silmaril/Calculi/ForspTypedCategory/Defs.lean)
and [comparison theorems](../../../Silmaril/Calculi/ForspTypedCategory/Thms.lean)
make these distinctions explicit. Names below are relative to
`Silmaril.Calculi.ForspTypedCategory`.

## Programs and functions

An `Interface` consists of a lexical history `Γ`, a top-first stack
shape `s`, and a proof that `Γ` avoids the reserved words. Newer
bindings may shadow older ones. Its semantic space is
`Env Γ × s.Meaning`. A program can extend the history and change the
shape. To use an existing typing derivation `p` at an input interface
`A`, take `present p : A ⟶ target A p`.

| Category | Equality of parallel arrows |
| --- | --- |
| `Interface` | Same emitted code and same total function on all semantic inputs (`arrow_ext`). |
| `Extensional` | Same total function, with a proof that some Forsp program denotes it. |

Both are mathlib categories. The first uses the image of syntax under
emission and denotation. Identity is an empty sequence. In `f ≫ g`,
the emitter prepends `f` to the code for `g`, and the action is
`g.act ∘ f.act`. This removes the choice of parentheses and empty
subsequences. Every arrow has a witness in the original
[typed syntax](../../../Silmaril/Calculi/ForspTyped/Model/Defs.lean).

The full functor `forgetCode` gives the second category as a quotient.
By `factor_iff`, a functor out of the first category factors uniquely
through it precisely when it identifies arrows with equal total
functions. The faithful functor `functions` interprets the quotient
in `Type`. Their composite is `semantics`. The functor `kleisli m`
returns the same result using `pure` in any lawful monad. It is faithful
when return is injective. It does not run an effect handler.

## Higher-order programs

`Arrow.thunk f s` pushes a function on a stack of shape `s`. It closes
over the current environment and accepts a stack of the input shape
of `f`. Only the body's result stack escapes. `thunk_congr` proves
that semantic equality survives thunking. `thunk_invoke` describes
both the result stack and the caller's bindings after `$name name`.

The [examples](../../../Silmaril/Calculi/ForspTypedCategory/Examples/Thms.lean)
include `(2 *) $f (f f) $f 5 f`. The second binding of `f` calls the
first one twice through its captured environment. The functor and the
labelled reference runner both give 20. The general law is composition
of an arbitrary unary function with itself. Function types allow all
total functions as semantic inputs. The category makes no assumption
that each such input has a runtime representative.

## Which observations are preserved?

* `balanced`, `body_eq` and `comp_words` show that erasure gives lists
  ending at instruction boundaries and takes composition to append.
  A quote in the prefix cannot consume an instruction from the suffix.
  `partial_comp` gives sequencing in the least-fixed-point semantics
  for any primitive relation on the reference carriers, including
  short-circuiting faults.
* `adequacy` uses the reference handler and a logically related input.
  There is exactly one finite outcome. It succeeds, preserves I/O
  and represents the semantic environment and stack, including
  higher-order values. Source pair labels may be reassigned. For
  ground outputs, `ground_iff` characterizes the semantic stack by
  successful execution at some fuel budget.
* `respects_visible` proves that typed programs preserve agreement
  on the stack and newest binding of each name. By
  `continuation_agreement` this suffices for equal ground observations
  after any compatible typed continuation from that input.
  `visible_iff` proves the converse when the intermediate stack and
  visible bindings are ground. Identity tests the stack and a fetch
  tests each visible binding. Groundness excludes functions even
  inside pairs.

Two kernel-checked counterexamples delimit these results. `n` and
`'() n cons car` give the same function but different full outcomes
from the same initial world because `cons` consumes a fresh label.
Changing the first number in `n $x 7 $x` changes the output history
and hence the function. No typed continuation can detect the change
in a ground result. Thus `forgetCode` is not faithful, and the model
of full histories is not fully abstract for these observations.

The [typing restrictions](forsp-typed.md#restrictions) apply throughout.
There is no typed recursion, I/O or evaluation of dynamically constructed
code. The execution theorems concern the Lean reference profile of
[Anthony Bonkoski's Forsp](https://xorvoid.com/forsp.html).

## Erasure and the logical relation

[Erasure](../../../Silmaril/Calculi/ForspTypedCategory/Erasure/Thms.lean)
sends every interface to the single object of
[ForspCategory](../../../Silmaril/Calculi/ForspCategory/Category/Thms.lean).
Its arrows are balanced lists of actual instructions. Composing
`erasure` with the reference relational functor gives `concrete`,
which keeps full stores and faults. Erasure and `forgetCode` are
jointly faithful.

An input to [`realizations`](../../../Silmaril/Calculi/ForspTypedCategory/Realization/Thms.lean)
is a `Realization A`, consisting of a semantic point, a concrete
store and a proof of the logical relation. Its action `lift f`
applies the typed function and chooses the unique store specified
by the partial semantics. This choice is noncomputable. The more
general `transport` also accepts relabelled code. Composition uses
the canonical emitted labels throughout.

There are two natural projections. `toMeaning` keeps the point.
`toStore` keeps the live store after embedding functions into
relations by their graphs. Naturality says that projecting before
or after running an arrow gives exactly the same result. Keeping
both components in the middle avoids needing a canonical closure
for each function or a canonical world for each input.

The [institutional comparison](../../../Silmaril/Calculi/ForspTypedCategory/Observation/Thms.lean)
uses the untyped Forsp institution. `stackModel A B` accepts related
inputs and observes only successful result stacks. For a ground
output stack, `equation_iff` and `refinement_iff` both characterize
pointwise stack equality on the domain of representable inputs.
Refinement gives inclusion of observations, which suffices here
because each input in that domain has exactly one result.
`full_refinement` uses inclusion in the full reference model to
prove indistinguishability after **every** compatible typed
continuation, even when the intermediate stack contains functions.
This is a family of models for the reference alphabet. No change
of signature or translation from a compiler language is required.

## Interaction trees and complete Elgot monads

The [interaction theorems](../../../Silmaril/Calculi/ForspTypedCategory/Interaction/Thms.lean)
use [ForspITree](../../../Silmaril/Calculi/ForspITree/Thms.lean).
`tree_relation_iff` identifies the finite tree outcomes with the
erased relational functor for every primitive relation on the
reference carriers. A typed program on a related input, with
reference replies, returns precisely the store of `transport` and
can neither block nor diverge. An open tree may still request
primitives. Different replies need not preserve typing.

The [Kleisli comparison](../../../Silmaril/Calculi/ForspTypedCategory/Effects/Thms.lean)
uses the shared [Elgot functor](../../../Silmaril/Calculi/ForspElgot/Kleisli/Thms.lean).
`trees` and `effects h` factor through erasure. Their arrows act on
successful or exceptional stores. A fault skips the suffix.
`fold_trees` is an equality of functors for **any** effectful handler
`h` in a lawful complete Elgot monad.

```lean
trees ⋙ (ForspElgot.foldHom h).kleisli = effects h
```

For `referenceHandler m`, primitive replies are returned with
`pure`. On related inputs, `reference_code` proves that the direct
interpretation equals `pure` of the successful full store. The proof
folds a finite path of reference replies. Injective return gives the
converse in `reference_code_iff`. The natural transformations
`toKleisli` and `toEffects` exhibit the same two projections in the
target Kleisli category.

`reference_value_cons` describes the separate value computation
`ForspElgot.denoteValue`. It extracts a representative of the
abstract stack head and preserves a related tail. On an empty
result stack, extraction reports underflow even though the command
has succeeded. `reference_value` covers both cases.

[Checked files](../../../Silmaril/Calculi/ForspTypedCategory/File/Thms.lean)
give executable typed arrows via `File.arrow`. `File.tree_iff` and
`File.elgot_iff` compare with the actual file runner, including the
loader's labels and trailing input. The latter needs injectivity of
`pure` on outcomes. `File.elgot` gives the forward result without it.
The [checks](../../../Silmaril/Calculi/ForspTypedCategory/Examples/Effects.lean)
extract the number 20 from the rebinding example, retain its input,
and also extract the higher-order closure itself from the prefix.
`trees_do_not_factor` uses allocation to rule out interpreting
these request trees through the pure quotient.

## Reproduce

```sh
N=Silmaril.Calculi.ForspTypedCategory.Examples.Effects
lake build --wfail "+$N"
make check CHECK_TARGETS="+$N"
lake env leanchecker --fresh "$N"
```

For just the total categories and the original machine comparison,
use `Silmaril.Calculi.ForspTypedCategory.Examples.Thms` instead.
