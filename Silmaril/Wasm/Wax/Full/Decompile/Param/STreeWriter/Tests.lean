module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter.Thms
public import Silmaril.Wasm.Verify.Kernel.Defs

@[expose] public section

/-! # A nested instance

`e0` is `if (do i32 { x_0 }) => i32 { if x_1 => i32 { x_0 } else { x_1 } } else { x_0 + x_1 }`:
an `if` inside a branch, and a block as the condition.
* `outputBytes_e0`: the general writer equation at `e0`, with bytes `bytes0`, by `stOut_writer`;
* `decodeModule_e0`: the certified decoder returns exactly `treeMod .i32 (stCode e0)`. This is
  checked by the kernel, independently of the general theorem. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

def e0 : STree :=
  .ite (.blk (.local 0)) (.ite (.local 1) (.local 0) (.local 1)) (.bin .add (.local 0) (.local 1))

def bytes0 : List UInt8 := OneFuncWriter.frameBytes (stBodyBytes e0)

theorem outputBytes_e0 : Binary.outputBytes (stOut e0) = .ok ⟨bytes0.toArray⟩ :=
  (stOut_writer (e := e0) (by decide)).1

theorem decodeModule_e0 : Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨bytes0.toArray⟩ =
    .ok (treeMod .i32 (stCode e0)) := by
  kernel_rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWriter.Tests
