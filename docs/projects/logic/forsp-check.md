# Checking Forsp text against simple stack types

`ForspCheck.checkFile` runs the [reference reader](forsp-syntax.md) and
elaborates the first object into a [typed program](forsp-typed.md). A
successful check certifies execution of the original text by
`ForspSyntax.runFile`. The checker also preserves the remaining objects as
input. It parses the whole file, so a syntax error in that input is reported.

## Try it

From the project root, run

```sh
lake build --wfail +Silmaril.Calculi.ForspCheck.Examples
lake env lean --stdin <<'LEAN'
module
meta import Silmaril.Calculi.ForspCheck.Examples
open Silmaril.Calculi.ForspCheck

#eval fileShape "(7 $x ^x 3 *)"
#eval fileShape "(($x ^x ^x *) $sq 6 sq)" [([0], .thunk Examples.one)]
#eval Examples.answer Examples.sq
#eval Examples.answer Examples.four
#eval fileShape "((7) $f (2 *) $f f)" [([2], .thunk Examples.one)]
LEAN
```

The first two checks return a one-number shape. The next two compute
`some 36` and `some 20` from the total denotations. The last check rejects
the call at `[4]`. The newer `f` expects a number and the stack is empty.

## Annotations

`fileShape text hints macros` returns a printable shape or an error. The
defaults are no hints and full reference macros. The same arguments to
`checkFile` return a [certificate](../../../Silmaril/Calculi/ForspCheck/Defs.lean)
on success. For a concrete example, `certificate text hints` extracts the
result with a proof of acceptance by reduction. Use `checkFile` for
runtime input and inspect the `Except` result.

Supply hints separately from the text as a list of instruction paths and
hints. Indices start at zero in each block. A quotation, `$x` or `^x`
counts once, including its expanded longhand. Extend a path to enter a
thunk. Unused, duplicate and misplaced hints fail the check.

- `.thunk s` specifies the **entire** argument stack, top first. The default
  is empty. The body determines its output shape. For
  `(($f (f f)) $twice (2 *) twice $four 5 four)`, let `one` denote one number.
  At `[0]` the argument is one function of type `.fn one one`. At
  `[0, 1]` and `[2]` the argument shape is `one`.
- `.literal a` selects a compatible type for a quoted datum. Standalone
  `'t` and `'()` default to Booleans. Use `.literal .atom` or
  `.literal .nil` respectively to treat them as ordinary data. Inside
  quoted pairs the defaults are atom and nil. A pair hint can specify
  component types, for example `.literal (.pair .bool .nil)` for `'(t)`.

## Guarantees and limits

The [checker](../../../Silmaril/Calculi/ForspCheck/Checker.lean) constructs
an intrinsic derivation and independently checks its erasure against the
input object, allowing differences only in pair labels. `checkObject body
hints Γ s` also accepts an explicit initial binding history and stack
shape. Open execution needs inputs related at those types. Files always
start with the reference primitive environment and an empty stack.

The [public theorems](../../../Silmaril/Calculi/ForspCheck/Thms.lean) include

- `fileShape_sound` gives a successful certificate and its safety guarantee
  from a successful shape check.
- `CheckedFile.safe` guarantees silent termination with the denoted
  environment and stack. At every fuel budget the original runner either
  has that result or can resume to it. File input and output are unchanged.
- `CheckedFile.ground_iff` identifies ground result stacks exactly.
  Higher-order results satisfy the typed logical relation.

This is a one-pass choice of types followed by erasure validation.
There is no unification, search or completeness claim. Rejection can mean
a missing thunk input or a different choice of literal type. Only the
monomorphic typed fragment is supported. Recursive calls, I/O, dynamic
evaluation and rebinding reserved words are outside it.

For the [executable regressions](../../../Silmaril/Calculi/ForspCheck/Examples.lean)
and kernel replay, run

```sh
make check CHECK_TARGETS=+Silmaril.Calculi.ForspCheck.Examples
lake env leanchecker --fresh Silmaril.Calculi.ForspCheck.Examples
```

The language reference is Anthony Bonkoski's [Forsp article](https://xorvoid.com/forsp.html).
