# Reading and running Forsp

`Silmaril.Calculi.ForspSyntax` turns text into [Forsp core objects](../../../Silmaril/Calculi/Forsp/Defs.lean).
The [core](../../../Silmaril/Calculi/Forsp/Machine.lean) executes those objects.
The first object in a file is the computation. Any remaining objects supply
input to the reference `read` primitive. For example, `(read print) (a b)`
prints the list `(a b)`.

## Try it

Build the theorem header and the executable examples with the pinned toolchain.

```sh
lake build --wfail +Silmaril.Calculi.ForspSyntax.Thms +Silmaril.Calculi.ForspSyntax.Examples
```

Put the following in a Lean file and run `lake env lean` on it.

```lean
module
meta import Silmaril.Calculi.ForspSyntax.Examples

open Silmaril.Calculi.ForspSyntax

#eval Examples.stack (runFile 32 Examples.square)
#eval quoteOnlyText? Examples.square
#eval Examples.fault (runTyped .symbol 10 Examples.shadow)
#eval Examples.stack (runTyped .primitive 10 Examples.shadow)
#eval Examples.stack (Forth.runNumbers 12 "(7 $12 12)")
#eval Examples.output (runFile 607 Examples.factorialFive)
```

The square returns 36. The shadowing example `(1 $quote quote)` faults on
the final `quote` in symbol mode and returns 1 in primitive mode. The
dictionary example returns 7. The factorial program prints 120. [Examples.lean](../../../Silmaril/Calculi/ForspSyntax/Examples.lean)
checks these outcomes and others by kernel reduction. The top of the stack
is first. A fuel budget counts core transitions. Inspect the full result
to distinguish a resumable `.more` from completion or failure.

## Reference reader

[Reader.lean](../../../Silmaril/Calculi/ForspSyntax/Reader.lean) defines
`lex`, `parseTokens`, `parse` and the tree of sibling `Forms`.
[Defs.lean](../../../Silmaril/Calculi/ForspSyntax/Defs.lean) interprets scalars
and expands macros. The tree keeps the original scalar spelling and distinguishes
a tick from the word `quote`. Whitespace and comments are discarded.

| Source | Reference objects emitted at the current list depth |
|---|---|
| `'` | The symbol `quote` |
| `$x` | `quote`, the scalar `x`, and the symbol `pop` |
| `^x` | `quote`, the scalar `x`, and the symbol `push` |
| `( … )` | One proper list of the recursively expanded objects |

Space, tab and LF separate words. A semicolon starts a comment through LF.
NUL ends the stream. Parentheses and enabled macro characters delimit
words even without spaces. CR and double quotes are ordinary word characters.
A dollar or caret scans the immediately adjacent scalar. It neither skips
whitespace nor takes a whole list. Thus `^ x` expands to `quote`, the
empty name, `push`, and `x`. Numeric keys also expand and can fail the
binding primitive's symbol guard.

`Number.reference` follows the C locale's signed decimal prefix conversion
and the reader's special test for zero. For instance, `-12tail` is −12.
Only `0` denotes zero. `00`, `+0` and `0x10` are symbols. The Lean
reader accepts Unicode strings of arbitrary length and leaves an out-of-range
prefix as a symbol. Comparison with C assumes valid UTF-8, a scalar that
fits its 20-byte buffer including the terminator, and defined integer conversion.

### One operand at execution time

An executed `quote` consumes exactly the next **expanded object**.
`('($x))` pushes the data list `(quote x pop)`. In `('$x)` the first tick
quotes the second quote symbol, after which the machine tries to execute
`x`. A list in instruction position creates a lexical closure. An unmatched
tick at the end of a list faults only if execution reaches it. It can occur
at the end of quoted data or in a closure that is never called.

The machine tests the reserved symbol before dictionary lookup. A binding
for `quote` is accessible through `^quote` but cannot override that test.
The generated `push` and `pop` names use ordinary lookup. For example,
`(9 $push ^missing)` leaves 9 above the symbol `missing`.

### Scope of the file runner

[Eval.lean](../../../Silmaril/Calculi/ForspSyntax/Eval.lean) uses
[`Reference.start` and `Reference.handler`](../../../Silmaril/Calculi/Forsp/Reference.lean).
The core assigns distinct identities to separate list occurrences and labels
input when it is read. `print` appends objects to an output log.

The file runner parses **all** input eagerly. A malformed unused suffix can
therefore fail before the computation starts. Unmatched parentheses, an
unterminated string in the string extension, and a file without a program
give reader errors. Non-list computations, missing quote operands and
primitive failures give core faults. The core's symbol guards, atomic
faults, integer operations and safe primitive set apply. The theorems below
concern Lean execution. They do not certify C memory behavior, pointer
operations, textual I/O or equivalence of the two interpreters.

## Independent syntax and recognition choices

Every runner accepts a final `Macros` argument. The default `.full`
enables all three macros. In `.quoteOnly`, dollar and caret are ordinary
word characters. In `.none`, the tick is ordinary too. These switches
leave the machine's reserved instruction unchanged. `quoteOnlyText?`
converts a reference file to tick-only text with explicit `pop` and `push`.
It returns `none` on a parse error or unprintable expansion. An empty
macro key has no standalone scalar spelling.

| Runner | Scalar interpretation | Installed primitives |
|---|---|---|
| `runFile` | Reference symbols and signed 64-bit numbers | Core reference profile |
| `runTyped` | Distinct names, string literals and complete signed decimal numbers | Core `pushName` and `popName` |
| `Forth.runNumbers` | Words remain strings until executed. On a dictionary miss a complete numeral becomes numeric data. | Core reference profile |
| `Forth.runStrings` | The data alphabet is empty. On a miss a complete numeral is pushed as its original name, including leading zeros. | Core `pushName` and `popName` |

The typed reader enables unescaped double-quoted strings. Its primitive
quote instruction is represented by the distinguished core symbol
`Name.quote`. In `.primitive` mode `quote` spells the ordinary name
`Name.word "quote"`. In `.symbol` mode it spells the reserved tag.
Ticks always emit the tag. A core `Obj.prim` in code is a literal and
cannot consume the next instruction. Neither typed mode installs a
first-class, rebindable primitive for consuming code.

The [Forth variants](../../../Silmaril/Calculi/ForspSyntax/Forth.lean) change
only instruction lookup. The current lexical dictionary takes precedence,
including for numeric spellings. Quoting bypasses recognition, so
`('12 12)` in the numeric variant leaves a number above a symbol.
`^12` still requires an actual binding. Failed recognition leaves
the name unbound. The typed and string-only runners have no input
primitive and ignore trailing objects after parsing. For other data types,
supply an `Alphabet S D` and a core handler to `evalFile`, or supply a
`Forth.Recognizer D` to `Forth.run`.

## What is proved

[Thms.lean](../../../Silmaril/Calculi/ForspSyntax/Thms.lean) gives the exact
hypotheses and conclusions.

- `parseTokens_iff` and `parse_iff` characterize success by the tree's
  token sequence. `parse_render` recovers any printable tree from its
  canonical text. Printability checks lexical restrictions, including
  which macros are enabled. It imposes no depth or quote-arity condition.
- `read_expand` preserves the entire object stream for any replacement
  spelling of the quote marker. `runs_expand` preserves exact relational
  core runs even for partial or nondeterministic primitive interpretations.
  `tick_step` gives the single-operand and missing-operand cases.
  `macro_resolves` proves the two labelled transitions up to forcing the
  current binding of the generated name.
- `runFile_iff` characterizes a returned core result by lexing to a
  tree's tokens, lowering to a program and input, and the core's
  `Within` relation. `quoteOnlyText?_correct` gives equality of the
  full results at every budget when conversion succeeds.
- `read_typed_modes_iff` characterizes equality of the two typed
  **object streams** by absence of the scalar spelling `quote`, even
  inside nested data and macro operands. String literals do not count.
  `primitive_quote_resolves` proves ordinary lookup of the word in primitive mode.
  `runTyped_modes` gives a sufficient condition for equality of runs.
- `Forth.bound` and `Forth.recognized` describe the binding and
  fallback cases. `Forth.run_eq` preserves any ordinary run on the
  **same objects** unless its result is an unbound-name fault for a
  spelling accepted by the recognizer.
- `Examples.read_factorialFive` and `Examples.read_omega` identify the
  programs parsed from text with the [core examples](../../../Silmaril/Calculi/Forsp/Examples.lean).
  `Examples.factorial_result` transfers the core's execution certificate
  to every budget of at least 607 transitions. The output is 120 and
  the final stack is empty. `Examples.omega_more` transfers divergence of
  self-application to suspension at every finite budget.

## Sources

Anthony Bonkoski, [Forsp: A Forth+Lisp Hybrid Lambda Calculus Language](https://xorvoid.com/forsp.html).
The article links the [original reader and evaluator](https://github.com/xorvoid/forsp/blob/0c2a5c3eb5029b262b2696f89cc5f5bd9a8910e3/forsp.c)
and the [self-evaluator](https://github.com/xorvoid/forsp/blob/0c2a5c3eb5029b262b2696f89cc5f5bd9a8910e3/examples/forsp.fp).
The [C comparison revision](https://github.com/xorvoid/forsp/blob/8b81fba32cb1036170f268f0b9131eddfdfecb65/forsp.c)
sequences the reads of list heads and tails explicitly. The SHA-256 of
that `forsp.c` is `76326dad40a25969c90054dcd97a50a908503c4409c29015f6a8248850bf32fc`.
