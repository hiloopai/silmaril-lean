# Lisp

[All projects](../README.md) · [Forsp](../forsp/README.md) · [Forth](../forth/README.md)

This Lisp has proper lists, unbounded integers, unary lexical closures,
recursion and pure primitives. Only the empty list is false. The
[guest evaluator](../../../Silmaril/Calculi/ForspLisp/Defs.lean) is
independent of Forsp. A [fixed Forsp program](../../../Silmaril/Calculi/ForspLisp/Source.lean)
interprets the same expressions as data. The language omits dotted
pairs, strings, macros and mutation. It makes no claim of Common Lisp
or Scheme conformance.

## Square a number in two vocabularies

Apply a closure to 7. Keep the expression and guest budget fixed and
change the [primitive vocabulary](../../../Silmaril/Calculi/ForspLisp/Profiles.lean).

Run from the repository root with the [pinned Lean toolchain](../../../lean-toolchain).

```sh
lake build --wfail +Silmaril.Calculi.ForspLisp.Thms
lake env lean -DwarningAsError=true --stdin <<'LEAN'
module
import Silmaril.Calculi.ForspLisp.Thms
meta import Silmaril.Calculi.ForspLisp.Demo
open Silmaril.Calculi.ForspLisp

def square := "((lambda (x) (* x x)) 7)"
#eval evalText Profiles.extended 30 square
#eval evalText Profiles.lists 30 square

example : evalText Profiles.extended 30 square = .ok (.done (.datum (.num 49))) := by
  rw [evalText_eq]
  rfl
LEAN
```

The input parses, so both outer results are `Except.ok`. With arithmetic,
the guest finishes with 49. With list primitives alone, it reports
`unbound "*"`. The proof rewrites execution in Forsp to the guest
evaluator and computes the result there.

## Language and interpreter

- [Guest forms and examples](../../../Silmaril/Calculi/ForspLisp/README.md#guest-language)
  cover `quote`, `lambda`, `rec`, `if` and application. Operands are
  evaluated left to right. The list vocabulary provides
  `list cons car cdr equal?`. The extension adds `+ - * =`.
- [Interpreter correctness](../../../Silmaril/Calculi/ForspLisp/Thms.lean)
  relates the guest evaluator to a finished host with one guest state
  on its stack. The observation includes returned closures, errors and
  suspended states. The interpreter needs a [custom host dictionary](../../../Silmaril/Calculi/ForspLisp/Host.lean).
  For `n` guest transitions, `16 + (n + 1) * 167` host transitions
  suffice. Primitive work counts as atomic.
- [Run Lisp in Forsp in Forsp](../logic/forsp-forth.md#run-lisp-and-forsp-in-forsp).
  Both the [bounded](../../../Silmaril/Calculi/ForspLisp/Composition.lean)
  and [unbounded](../../../Silmaril/Calculi/ForspMetaTree/Composition.lean)
  outer Forsp interpreters retain the Lisp guest budget.

The [interpreter guide](../../../Silmaril/Calculi/ForspLisp/README.md)
includes the source references, a recursive factorial and resumption tests.
