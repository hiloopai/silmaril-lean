module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.Thms
public import Silmaril.Wasm.Verify.Kernel.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Thms

@[expose] public section

/-! # One resolved `if` body through the production writer

The instance is `if x_0 => i32 { x_1 } else { x_0 + x_1 }`, and `body0` is its resolved body.
* `emits_body0`: the expression writer emits `bb0`. This is the merged `rb_expr`, with the bytes
  identified by a kernel-checked run.
* `outputBytes_body0`: the general writer equation `outputBytes_oneFuncOut` at `body0`. The bytes
  `bytes0` include the `name` custom section.
* `decodeModule_body0`: the certified decoder returns exactly `iMod`. This is checked by the
  kernel, not obtained through `Task.iteGrammar`, which is still open.
* `itBodyBytes_0`: `itBodyBytes` at the instance is `bb0`, so the byte-size bound holds there. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The resolved body of `if x_0 => i32 { x_1 } else { x_0 + x_1 }`. -/
def body0 : List Target.BInstr :=
  [.localGet 0, .if () (some (.valType .i32)) [.localGet 1]
    [.localGet 0, .localGet 1, .binOp (.i32 .add)]]

/-- Its expression bytes: `local.get 0`, `if (result i32)`, `local.get 1`, `else`,
`local.get 0`, `local.get 1`, `i32.add`, `end`, `end`. -/
def bb0 : List UInt8 := [32, 0, 4, 127, 32, 1, 5, 32, 0, 32, 1, 106, 11, 11]

/-- The production writer's bytes. -/
def bytes0 : List UInt8 :=
  [0, 97, 115, 109, 1, 0, 0, 0, 1, 7, 1, 96, 2, 127, 127, 1, 127, 3, 2, 1, 0, 7, 7, 1, 3, 114,
   117, 110, 0, 0, 10, 17, 1, 15, 0, 32, 0, 4, 127, 32, 1, 5, 32, 0, 32, 1, 106, 11, 11, 0, 36, 4,
   110, 97, 109, 101, 1, 6, 1, 0, 3, 102, 95, 48, 2, 13, 1, 0, 2, 0, 3, 120, 95, 48, 1, 3, 120, 95,
   49, 4, 6, 1, 0, 3, 116, 95, 48]

/-- The expression writer emits `bb0` for `body0`, from any state. The merged readback law
`rb_expr` gives some bytes; a run from the empty state identifies them. -/
theorem emits_body0 : Binary.Decode.Emits (Binary.expr body0) bb0 := by
  have hf : Binary.Decode.Fits.instrs body0 := by
    simp [body0, Binary.Decode.Fits.instrs, Binary.Decode.Fits.instr, Binary.Decode.Fits.blockType,
      Binary.Decode.Fits.valType]
  obtain ⟨bs, he, -⟩ := Binary.Decode.rb_expr body0 hf
  have hrun : ((Binary.expr body0).run {}).map (·.2.bytes.toList) = .ok bb0 := by kernel_rfl
  rw [he {}] at hrun
  have : bs = bb0 := by simpa [Except.map] using hrun
  exact this ▸ he

/-- `body0` is R's resolved body (#9558) of the instance. -/
theorem body0_eq : itBcode (.local 0) (.local 1) (.bin .add (.local 0) (.local 1)) = body0 := rfl

theorem itBodyBytes_0 : itBodyBytes (.local 0) (.local 1) (.bin .add (.local 0) (.local 1)) = bb0 := by
  kernel_rfl

theorem frameBytes_bb0 : frameBytes bb0 = bytes0 := by
  kernel_rfl

/-- The general writer equation at `body0`: the production writer's bytes are `bytes0`. -/
theorem outputBytes_body0 : Binary.outputBytes (oneFuncOut body0) = .ok ⟨bytes0.toArray⟩ := by
  rw [← frameBytes_bb0]
  exact outputBytes_oneFuncOut emits_body0 (by kernel_rfl) (by kernel_rfl)
    (by rw [show (codeContent bb0).length = 17 by kernel_rfl]; decide)

theorem decodeModule_body0 : Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨bytes0.toArray⟩ =
    .ok (iMod (.local 0) (.local 1) (.bin .add (.local 0) (.local 1))) := by
  kernel_rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.Tests
