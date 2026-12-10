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

## Reproduce

```sh
N=Silmaril.Calculi.ForspTypedCategory.Examples.Thms
lake build --wfail "+$N"
make check CHECK_TARGETS="+$N"
lake env leanchecker --fresh "$N"
```
