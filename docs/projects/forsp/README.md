# Forsp

[All projects](../README.md) · [Forth](../forth/README.md) · [Lisp](../lisp/README.md)

Forsp executes a list of instructions on a stack. A nested list creates a
lexical closure. The [core machine](../../../Silmaril/Calculi/Forsp/Defs.lean)
leaves the choice of data, storage and primitives to the implementation.
The [reference profile](../../../Silmaril/Calculi/Forsp/README.md#reference-profile-and-boundaries)
uses signed 64-bit integers, wrapping arithmetic and object I/O.

## Check and run a square

`$x` binds the top item. Each `^x` pushes the bound value back.
The two copies supply the operands of `*`.

Run from the repository root with the [pinned Lean toolchain](../../../lean-toolchain).

```sh
lake build --wfail +Silmaril.Calculi.ForspCheck.Examples
lake env lean -DwarningAsError=true --stdin <<'LEAN'
module
import Silmaril.Calculi.ForspCheck.Examples
meta import Silmaril.Calculi.ForspCheck.Examples
open Silmaril.Calculi

def square := "(7 $x ^x ^x *)"
example : ForspCheck.fileShape square = .ok ForspCheck.Examples.one := rfl
#eval ForspSyntax.Examples.stack (ForspSyntax.runFile 32 square)
#eval ForspCheck.fileShape "(7 *)"
LEAN
```

The proof checks that the inferred output stack holds one number.
Execution gives `some [.data 49]`. Checking `(7 *)` reports `badStack`
at `*` because only one operand is available. The
[text checker](../logic/forsp-check.md) certifies silent termination of
accepted programs under the reference profile. It covers a simply typed
subset and can reject programs that run successfully.

## Choose a semantics

- [Reader and profiles](../logic/forsp-syntax.md) explain what becomes
  a name, literal or primitive. [Compare the same input](../logic/forsp-forth.md#compare-literals-and-snapshot-identity)
  under different readers and storage policies. See the
  [core theorems](../../../Silmaril/Calculi/Forsp/Thms.lean) and
  [source references](../../../Silmaril/Calculi/Forsp/README.md#sources).
- [Compositional semantics](../logic/forsp-semantics.md) follows primitive
  requests through interaction trees, complete Elgot monads and the
  [untyped](../logic/forsp-category.md) and [typed](../logic/forsp-typed-category.md)
  program categories. A returned value alone can hide changes to the store.
- [Run Forsp in Forsp](../logic/forsp-forth.md#run-lisp-and-forsp-in-forsp).
  The [unbounded interpreter](../../../Silmaril/Calculi/ForspMetaTree/Thms.lean)
  preserves the open weak tree after decoding. The standalone text
  interpreter has separate executable tests.

## Languages hosted by Forsp

[Lisp](../lisp/README.md) uses a fixed Forsp interpreter with a custom
dictionary. [Forth](../forth/README.md) can use [reference stack words](../logic/forth-forsp.md)
or [forward effectful requests](../forth/semantics.md#run-effectful-forth-in-forsp).
Other translations cover [call-by-push-value](../../../Silmaril/Calculi/ForspCBPV/README.md),
[λSSA and λRTL](../logic/forsp-semantics.md#compile-to-forsp) and
[straight-line Wasm integer instructions](../forsp-wasm.md).
