module

public import Silmaril.Wasm.Wax.Full.Decompile.ExportOrder.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs

@[expose] public section

/-! # Explicit export-order normalization

Production `Convert.decompile` writes each export as an attribute of the field it targets, so it
accepts only modules whose export section is already in field order and rejects every other
order (`ExportOrder`). This topic does **not** change that: nothing here reorders exports
silently, and production `Convert` is untouched.

Instead, the caller asks for normalization **explicitly**, by running the production pipeline on
`ExportOrder.withFieldOrderExports m`, the module `m` with its export section regrouped in field
order. The definitions name that request:
* `SameExceptExports m₁ m₂`: `m₁` and `m₂` agree on every field except possibly `exports`
  (types, imports, tags, globals, memories, tables, funcs, data, elems, start);
* `NormalizedRoundTrip m`: production `RoundTrip.pipeline` (decompile, render, parse,
  `RoundTrip.compileCore`) maps `withFieldOrderExports m` to itself.

**Scope.** This is a Core-level statement: the result equals `m` except for the export list,
which is a permutation of `m`'s (under the bounds in `ExportNormalize.Thms`). It is **not**
semantic or observational equivalence: export order is observable (for example through the
JS API's `WebAssembly.Module.exports` and the order of an instance's exports object), so a
module whose export order differs from the original is a different program to such observers.
Round trips that preserve the exact original export order remain open. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.ExportNormalize

open Silmaril.Wasm
open Silmaril.Wasm.Wax.Full.Decompile.ExportOrder

/-- `m₁` and `m₂` agree on every field except possibly `exports`. -/
def SameExceptExports (m₁ m₂ : Wasm.Module) : Prop :=
  { m₁ with exports := [] } = { m₂ with exports := [] }

/-- **Normalized round trip**: the production pipeline maps the field-order representative of `m`
to itself. -/
def NormalizedRoundTrip (m : Wasm.Module) : Prop :=
  RoundTrip.pipeline (withFieldOrderExports m) = .ok (withFieldOrderExports m)

end Silmaril.Wasm.Wax.Full.Decompile.ExportNormalize
