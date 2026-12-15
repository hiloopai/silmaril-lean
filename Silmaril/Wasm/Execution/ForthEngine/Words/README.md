# Wasm word imports for the resident Forth engine

A [descriptor](Defs.lean) separates the name used by the Forth program
from the Wasm module and export names. For example, the source word
`/mod` can call `integer.divide` with two i32 parameters and two i32
results. The last parameter and the last result are on top of the Forth
stack. Zero inputs and zero outputs are supported.

Run `Words.check words reserved typeBase` before generating imports and
types. It rejects unrepresentable counts, empty names, whitespace as
recognized by Lean's `Char.isWhitespace`, reserved names, duplicate
source names and duplicate import pairs. Source comparisons use
`String.toLower`. Both parts of a Wasm import pair match exactly. The
caller supplies the syntax and builtin names to reserve. The raw builders
do not run these checks. The assembler must also bound the size of its
other sections and validate the assembled module.

In [the linking API](Link.lean), a dictionary maps a module name to a
ready Core instance. `resolveAll?` returns function addresses in declaration
order. It rejects missing exports, host functions and any mismatch with
the exact closed type. Re-exported Wasm functions keep their original
module. The Core types carry the full arities, including multiple returns.
Word indices start at zero. Each singleton type group occupies one position
beginning at `typeBase`.

The [theorems](Thms.lean) characterize the checks in both directions,
connect the generated imports to Core type allocation, prove argument
typing and show that bindings survive function allocation. `call_steps`
runs a real `Core.invoke` in the caller's frame, preserving the actual
final store for values, traps and throws. `invoke_body` lifts a provider
body proof for any signature in this ABI. This is a forward reduction.
Termination and isolation do not follow from a type check.

`Preserves` states a sufficient condition on successful calls. Existing
function instances remain in place, and all VM memories and tables have
their original contents. The provider can change unrelated resources.
No private memory address crosses the ABI. An embedding with callbacks
must still establish the condition, including for any reentry.

See the [interchangeable dictionaries](../Providers/README.md),
the [Forth project](../../../../../docs/projects/forth/README.md)
and [rejection and ordering tests](Tests.lean). From the repository root
run the following checks with the pinned Lean toolchain.

```sh
make check CHECK_TARGETS='+Silmaril.Wasm.Execution.ForthEngine.Words.Tests'
lake env leanchecker --fresh Silmaril.Wasm.Execution.ForthEngine.Words.Tests
```
