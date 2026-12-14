# Abstract Forth and an integer dialect

[Forth project](../forth/README.md)

The [abstract machine](../../../Silmaril/Calculi/Forth/Defs.lean) executes finite
sequences of words with a fixed dictionary. The
[text interpreter](../../../Silmaril/Calculi/Forth/Concrete/Defs.lean) compiles
a small Forth dialect to that machine. Both are pure Lean functions.
The executable modules require only Lean. The category and order instances
use the repository's pinned Mathlib.
The [Forsp translations](forth-forsp.md) cover recursive dictionaries and
stack-word closures under two primitive profiles.

## Run and check

From the repository root, using the pinned toolchain, run

```sh
lake build --wfail +Silmaril.Calculi.Forth.Concrete.Thms +Silmaril.Calculi.Forth.Examples \
  +Silmaril.Calculi.Forth.Maps.Thms +Silmaril.Calculi.Forth.Implementations.Thms
```

To evaluate a string, put the following in a Lean file and use
`lake env lean <file>`. The result is `.ok [120]`.

```lean
module
meta import Silmaril.Calculi.Forth.Concrete.Defs
open Silmaril.Calculi.Forth.Concrete
#eval interpret ": fact dup 0= if drop 1 else dup 1 - recurse * then ; 5 fact" 128
```

The [regressions](../../../Silmaril/Calculi/Forth/Examples.lean) also exercise
shadowing, nested conditionals, malformed programs, nontermination within a
budget, short stacks, operand order and the exact budget for a call.

## Words and execution

A `Word A N P` distinguishes a literal atom in `A`, a symbol in `N`
to call, a primitive index in `P`, and a two-way branch naming two blocks.
Even if all three alphabets are strings, a literal never triggers lookup.
A `Machine` supplies a partial dictionary, a total primitive handler
returning a stack or a fault, and a flag test. Recursive and mutually
recursive dictionaries need no well-foundedness assumption.

The head of the data stack is its top. A call saves the remaining code,
enters the resolved body and returns with the callee's data stack. A branch
pops a flag and enters a one-call block for the selected name. Only that
name is resolved. Each dispatch, return and final halt costs one step.
An empty program needs one step. This budget bounds machine transitions.
It does not meter compilation, dictionary lookup cost, allocation or work
inside a primitive.

| Observation of `Machine.run` | Meaning |
| --- | --- |
| `none` | The budget expired before a terminal observation. |
| `some (.error e)` | Unknown address, stack underflow or invalid operand. |
| `some (.ok s)` | Final data stack. |

[`Eval`](../../../Silmaril/Calculi/Forth/Thms.lean) describes finite evaluation
without a budget. `eval_iff_run`, `Eval.deterministic` and `Eval.eventually`
cover stacks and faults. `run_extends` preserves a successful run at the
same budget when a dictionary gains entries but retains every previous binding.

## Text and binding

Space, tab, CR and LF separate tokens. ASCII letters are case-insensitive.
Integers use Lean's decimal `String.toInt?` and unbounded `Int`. The compiler
resolves completed user definitions first, built-in words second, and numbers
last. Delimiters must be separate tokens.

* `: name … ;` reserves a fresh address and publishes the name after
  the body. Numeric names and the six control tokens are reserved. A
  redefinition may use the old binding. Compiled calls, including those in
  earlier top-level code, keep their original addresses.
* `RECURSE` calls the current definition's reserved address. The text
  language has no forward references. `IF … [ELSE …] THEN` inside a
  definition compiles to private dictionary blocks, with an empty default
  false block. Conditionals nest. Any nonzero flag selects the true block.
* The stack words are `DUP DROP SWAP OVER ROT NIP TUCK 2DUP 2DROP`.
  Arithmetic and comparison words are `+ - * / = < 0=`. Division truncates
  toward zero and faults on zero. Comparisons return −1 or 0.

`parse` processes the whole source before execution, so a compilation
error takes priority over an earlier runtime fault.
[`interpret_ok_iff`](../../../Silmaril/Calculi/Forth/Concrete/Thms.lean) identifies
successful text interpretation with evaluation of the program returned by
this compiler. There is no independent grammar or proof of Forth standard
conformance. The dialect omits comments, memory, I/O, immediate words,
return-stack access, counted loops and machine-cell overflow.
For optional stack checking, signed cells and a separate dialect with
a heap and byte streams, see [Forth interpreters and types](../forth/dialects.md).

## Maps and resource limits

[Alphabets](../../../Silmaril/Calculi/Forth/Maps/Defs.lean) form a category with
componentwise functions. The program functor maps words pointwise and
preserves concatenation. [Presentations](../../../Silmaril/Calculi/Forth/Maps/Thms.lean)
add a machine. Their arrows commute with dictionary lookup, primitive
application and flag testing. The forgetful functor retains the alphabet.
`rename` transports even recursive dictionary addresses along a bijection.
`run_map` preserves every bounded observation. `eval_map_iff` reflects
unbounded outcomes up to a preimage, since an atom map can merge values.
`StackOp.apply_map` works for any map of cells.

The [three word languages](forth-languages.md) extend this account to raw
tokens with decoders, atom-and-symbol tokens and explicit instructions.
Hiding operations in dictionary entries preserves and reflects evaluation
with a bounded increase in the number of steps.

[Implementations](../../../Silmaril/Calculi/Forth/Implementations/Defs.lean)
of a deterministic partial specification return a correct answer or refuse.
They are mathematical functions ordered by inclusion of their answer graphs.
The [bounded distributive lattice](../../../Silmaril/Calculi/Forth/Implementations/Thms.lean)
has executable fallback as join, agreement as meet, and constant refusal
as bottom. Determinism ensures that overlapping answers agree. Top uses
classical choice and need not be computable.

`Machine.approx` deliberately collapses faults and timeouts into refusal.
Its specification accepts only successful stacks. These approximations start
at bottom, increase with fuel, and are pointwise eventually complete.
`approx_isLUB` identifies their least upper bound as top. No uniform fuel
bound is asserted.

## References

The Forth standard describes [colon definitions](https://forth-standard.org/standard/core/Colon),
[RECURSE](https://forth-standard.org/standard/core/RECURSE),
[IF](https://forth-standard.org/standard/core/IF) and the
[core words](https://forth-standard.org/standard/core).
For the related stack language, see [xorvoid's Forsp article](https://xorvoid.com/forsp.html)
and its [pinned evaluator](https://github.com/xorvoid/forsp/blob/0c2a5c3eb5029b262b2696f89cc5f5bd9a8910e3/forsp.c).
