module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.GlobalField.Defs

@[expose] public section

/-! # Defined numeric globals with a single constant initializer

`NumConstGlobal g` admits a defined global of any numeric value type (`i32`, `i64`, `f32`,
`f64`), either mutability, whose initializer is one constant of that type: `i32.const` or
`i64.const` for every bit pattern, `f32.const` or `f64.const` for every bit pattern (signed zeros,
infinities, NaN payloads, subnormals). It contains #8394's `I32ConstGlobal`.

`NumericTypeImportsNumGlobals` is #8394's module shape `typeImportsGlobalsModule` with these
globals. The subprofile is a condition for the canonical text read-back, not Wasm validation.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm

/-- A defined numeric global, either mutability, initialized by one constant of its type. -/
def NumConstGlobal (g : Global) : Prop :=
  (g.type.value = .num (.int .i32) ∧ ∃ b, g.init = [.intConst .i32 b]) ∨
  (g.type.value = .num (.int .i64) ∧ ∃ b, g.init = [.intConst .i64 b]) ∨
  (g.type.value = .num (.float .f32) ∧ ∃ b, g.init = [.floatConst .f32 b]) ∨
  (g.type.value = .num (.float .f64) ∧ ∃ b, g.init = [.floatConst .f64 b])

/-- #8388's types and mixed imports followed by `NumConstGlobal` globals. -/
def NumericTypeImportsNumGlobals (m : Wasm.Module) : Prop :=
  ∃ ds ims gs, (∀ d ∈ ds, NumericDeclOK d) ∧ (∀ im ∈ ims, NumericImportOK ds.length im) ∧
    (∀ g ∈ gs, NumConstGlobal g) ∧ m = typeImportsGlobalsModule ds ims gs

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
