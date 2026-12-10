# Lisp in Forsp

One [Forsp program](Source.lean) interprets Lisp S-expressions as data. Its
code is independent of the input, the guest fuel and the primitive vocabulary.
`evalText` reads that program with the [shared Forsp reader](../ForspSyntax/Defs.lean),
quotes the Lisp input, and runs the [Forsp machine](../Forsp/README.md).
`interpret` accepts a `Datum` directly. Both use the same interpreter object.

## Try it

Run from the repository root with the pinned Lean toolchain.

```sh
lake build --wfail +Silmaril.Calculi.ForspLisp.Thms +Silmaril.Calculi.ForspLisp.Checks
lake env lean --stdin <<'LEAN'
module
import Silmaril.Calculi.ForspLisp.Demo
meta import Silmaril.Calculi.ForspLisp.Demo
open Silmaril.Calculi.ForspLisp

#eval evalText Profiles.lists 30 Demo.capture
#eval evalText Profiles.lists 105 Demo.copy
#eval evalText Profiles.lists 206 Demo.factorial
#eval evalText Profiles.extended 205 Demo.factorial
#eval evalText Profiles.extended 206 Demo.factorial
#eval (evalText Profiles.lists 100 Demo.spin).map State.terminal
#eval evalText Profiles.extended 30 "((lambda (op) (op 15 7)) -)"
LEAN
```

The first two programs produce `7` and `(a (b 2) c)`. The next three
run exactly this guest program.

```lisp
((rec fact (n) (if (= n 0) 1 (* n (fact (- n 1))))) 5)
```

With list primitives alone, the error names the unbound `=`. With arithmetic,
step 205 returns `120` to the halt frame and step 206 finishes. The last two
examples report `false` for the looping program's terminal flag and `8` for
a subtraction passed as a first-class function.

[Checks](Checks.lean) also exercises error order, lexical capture, primitive
shadowing, reader failures, every prefix through 31 steps of four programs,
and resumption of factorial after 100 steps. Run `make check` for the
repository suite.

## Guest language

[Defs](Defs.lean) defines the guest without importing Forsp.

| Form | Meaning |
| --- | --- |
| Signed decimal integer or `()` | Literal |
| Symbol | Look up the newest lexical binding, then the primitive vocabulary |
| `'d` or `(quote d)` | Return the datum, including any nested lists or symbols |
| `(lambda (x) body)` | Capture the current environment |
| `(rec f (x) body)` | A closure that also binds itself to `f` on application |
| `(if test yes no)` | Evaluate the test and just one arm. Only `()` is false |
| `(operator arg ...)` | Evaluate operator, then operands from left to right, then apply |

The four special-form names are reserved in operator position. Malformed
forms fail only when reached. Closures take one argument. The parameter
shadows the recursive name if the two coincide. Primitives accept lists of
data and return a datum or an error message. Functions can be passed to and
returned by closures. Passing a function to a primitive raises `expectedData`.

[Profiles](Profiles.lean) supplies `list cons car cdr equal?` and an extension
with binary `+ - * =`. Integers are unbounded. Comparisons return the symbol
`t` or the empty list. To add a primitive, supply a `Profile` of type
`String → Option (List Datum → Except String Datum)`. `Profiles.extend` keeps
existing bindings on collisions.

This subset has proper lists and pure primitives. It has no dotted pairs,
strings, macros or mutation. The [text adapter](Demo.lean) uses the Forsp
lexer's whitespace, comments and end-of-input rules in quote-only mode.
A tick wraps the next datum in a two-element Lisp list. The adapter requires
exactly one datum. There is no Common Lisp or Scheme conformance claim.

## Where evaluation happens

The [instruction blocks](Program.lean) expand to the literal Forsp source.
For example, a pending conditional unpacks its two arms, caller environment
and continuation. Forsp tests the returned value and constructs the next
state in the selected thunk.

```text
unpack $yes $no $env $k truth ':yes hasTag
  ($tmp ^k ^env ^yes mkEval ^self self)
  ($tmp ^k ^env ^no  mkEval ^self self)
choose $selected selected
```

`$x` binds the top of the stack. `^x` pushes the binding. `choose` moves
one of two values onto the stack. The symbol `selected` calls the thunk.
`^self self` passes the loop to itself and calls it. The loop checks for a
terminal state or zero fuel before each transition.

[Host](Host.lean) gives the complete primitive interface. It shares the
guest's shallow syntax view, lookup, binding, truth test and primitive
contract. The remaining words inspect tags, unpack or construct records and
lists, decrement fuel, or manipulate host bindings and the stack. No handler
calls `step` or `run`. The Forsp program schedules operand evaluation, saves
and resumes frames, binds a closure's parameter in its captured environment,
and handles errors. The source requires this host alphabet and dictionary.

## Proof boundary

The [theorem header](Thms.lean) relates the independent guest transition
function and finite relation `Reaches` to the core's `Forsp.Runs`. The
[observation relation](Spec.lean) requires a finished host with exactly one
guest state on its stack.

- `Host.handler_local` excludes control transfer from primitives.
  `Host.readSource_eq` identifies the parsed Forsp file with the assembled
  object by kernel reduction. `evalText_eq` covers every input string,
  propagating reader errors and otherwise agreeing with the guest run.
- `run_start` and `run_resume` give the exact final host store for any
  host fuel at least `Host.budget n = 16 + (n + 1) * 167`. This counts core
  transitions. Lookup, arithmetic and other primitive work count as atomic.
  `run_add` justifies resuming with the remaining guest budget.
- `observes_start_iff` and `observes_resume_iff` give both directions for
  any complete host run. Outcomes include errors and full suspended states.
  `reaches_iff` covers all finite prefixes. `succeeds_iff` quantifies over
  both fuels and preserves the whole value, including captured bindings.
- `Extends.run` permits a change only when the smaller vocabulary gives an
  unbound-name error. `Extends.observes` preserves successful observations
  at the same budget. `Profiles.extends_lists` applies this to the demos.
- `Demo.factorial_five` proves the result on the text above.
  `Demo.spin_live` proves that the recursive loop stays live at every
  budget by exhibiting a repeating state. A single suspension alone gives
  no such guarantee.

The proofs [simulate blocks](../../Proofs/Calculi/ForspLisp/Blocks.lean),
[check the guest cases](../../Proofs/Calculi/ForspLisp/Transition.lean) and
[iterate](../../Proofs/Calculi/ForspLisp/Execution.lean). The executable
modules import none of these proofs. The theorems are about the Lean machines
and the specified reader. They assume no external Lisp or C implementation.

## Lisp in Forsp in Forsp

The optional [composition header](Composition.lean) connects both
interpreters. `realizes` instantiates the [self-interpreter's](../ForspMeta/README.md)
general relation. `realizes_nested` composes it with the Forsp realization
using `Realizes.comp`. The outer budget is `ForspMeta.budget (Host.budget n)`.
`interpret_nested` gives the executable equality for every profile, datum
and guest budget. The Lisp runtime and its main theorem header remain
independent of the self-interpreter.

After the build above, this returns `42` via both interpreters.

```sh
lake env lean --stdin <<'LEAN'
module
import Silmaril.Calculi.ForspLisp.Composition
meta import Silmaril.Calculi.ForspLisp.Demo
meta import Silmaril.Calculi.ForspMeta.Program
open Silmaril.Calculi Silmaril.Calculi.ForspLisp

#eval (ForspMeta.interpret Host.rules (Host.handler Profiles.extended) (Host.budget 11)
  (Host.start 11 (.list [.sym "+", .num 19, .num 23]))).bind Host.observe
LEAN
```

## References

Anthony Bonkoski, [Forsp](https://xorvoid.com/forsp.html), including the
[interpreter](https://github.com/xorvoid/forsp/blob/8b81fba32cb1036170f268f0b9131eddfdfecb65/examples/forsp.fp)
and [factorial](https://github.com/xorvoid/forsp/blob/8b81fba32cb1036170f268f0b9131eddfdfecb65/examples/factorial.fp)
examples of thunk selection and self-application.
