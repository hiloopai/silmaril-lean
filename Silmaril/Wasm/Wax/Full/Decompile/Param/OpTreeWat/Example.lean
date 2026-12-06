module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWat.Thms
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWat.Thms

/-! # A nested operator tree through canonical Core WAT

`nested` is `(x_0 + x_1) - ((x_1 * x_0) rotl (x_0 ^ x_1))`: three levels, with additive,
multiplicative, bitwise and rotation operators and both parameters. Its stack code is eleven
instructions. `nested_canonicalReadback_i32` and `nested_canonicalReadback_i64` are
kernel-checked instances of the unconditional `treeMod_canonicalReadback`, at both widths. The
`#guard` pins the rendered canonical text at `i64` and is an executable check only.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWatExample

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Wax.Full.Decompile.Param

def nested : OpTree :=
  .bin .sub (.bin .add (.param 0) (.param 1))
    (.bin .rotl (.bin .mul (.param 1) (.param 0)) (.bin .xor (.param 0) (.param 1)))

theorem nested_code_length : (nested.code .i64).length = 11 := rfl

/-- **Kernel-checked**: the nested `i32` module round-trips through canonical Core WAT. -/
theorem nested_canonicalReadback_i32 :
    canonicalReadback? (treeMod .i32 (nested.code .i32)) =
      some (treeMod .i32 (nested.code .i32)) :=
  treeMod_canonicalReadback .i32 nested

/-- **Kernel-checked**: the nested `i64` module round-trips through canonical Core WAT. -/
theorem nested_canonicalReadback_i64 :
    canonicalReadback? (treeMod .i64 (nested.code .i64)) =
      some (treeMod .i64 (nested.code .i64)) :=
  treeMod_canonicalReadback .i64 nested

#guard (moduleSyntax? (treeMod .i64 (nested.code .i64))).bind
    Silmaril.Wasm.Binaryen.Toolkit.renderWatDocument? ==
  some ("(module (type (func (param i64 i64) (result i64))) (func (type 0) (local) " ++
    "local.get 0 local.get 1 i64.add local.get 1 local.get 0 i64.mul local.get 0 local.get 1 " ++
    "i64.xor i64.rotl i64.sub) (export \"run\" (func 0)))")

end Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWatExample
