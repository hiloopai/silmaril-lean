module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.Thms
public import Silmaril.Wasm.Verify.Kernel.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Thms

@[expose] public section

/-! # One resolved `if` body through the production writer

The instance is `if x_0 => i32 { x_1 } else { x_0 + x_1 }`, and `body0` is its resolved body.
* `emits_body0`: the expression writer emits `bb0`. This is the merged `rb_expr`, with the bytes
  identified by a kernel-checked run.
* `outputBytes_body0`: the general writer equation `outputBytes_oneFuncOut` at `body0`. The bytes
  `bytes0` include the `name` custom section.
* `decodeModule_body0`: the certified decoder returns exactly `iMod`. This is checked by the
  kernel, independently of the general `itBodyBytes_grammar`.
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

/-! ### One memory -/

/-- `i32.load offset=8 align=4` of `x_0`, then `+ x_1`. -/
def memBody : List Target.BInstr :=
  [.localGet 0, .load 0 { align := 4, offset := 8 } .i32, .localGet 1, .binOp (.i32 .add)]

def memBb : List UInt8 := [0x20, 0, 0x28, 2, 8, 0x20, 1, 0x6A, 0x0B]

/-- The production writer's exact bytes for one memory with limits `1` to `2`. -/
def memBytes : List UInt8 := frameMemBytes 1 (some 2) memBb

/-- The expression writer emits `memBb` for `memBody`, from any state (merged `rb_expr`, with the
bytes identified by a kernel run). -/
theorem emits_memBody : Binary.Decode.Emits (Binary.expr memBody) memBb := by
  have hf : Binary.Decode.Fits.instrs memBody := by
    simp [memBody, Binary.Decode.Fits.instrs, Binary.Decode.Fits.instr,
      Binary.Decode.Fits.memArg]
  obtain ⟨bs, he, -⟩ := Binary.Decode.rb_expr memBody hf
  have hrun : ((Binary.expr memBody).run {}).map (·.2.bytes.toList) = .ok memBb := by kernel_rfl
  rw [he {}] at hrun
  have : bs = memBb := by simpa [Except.map] using hrun
  exact this ▸ he

/-- The general writer equation at `memBody`. -/
theorem outputBytes_mem : Binary.outputBytes (oneFuncMemOut 1 (some 2) memBody) =
    .ok ⟨memBytes.toArray⟩ :=
  outputBytes_oneFuncMemOut 1 (some 2) emits_memBody (by kernel_rfl) (by kernel_rfl)
    (by rw [show (codeContent memBb).length = 12 by kernel_rfl]; decide)

/-- The certified decoder returns exactly the Core module with the memory. -/
theorem decodeModule_mem : Silmaril.Wasm.Binary.Core.Decode.decodeModule ⟨memBytes.toArray⟩ =
    .ok (memMod 1 (some 2)
      [.localGet ⟨0⟩, .intLoad .i32 none ⟨0⟩ ⟨⟨2, by decide⟩, 8⟩, .localGet ⟨1⟩,
        .intBinOp .i32 .add]) := by
  kernel_rfl

/-- The whole chain at the fixture: the production writer's result, fed to the certified
decoder, is the Core module with the memory and the load. Body grammar comes from the merged
`CoreGrammar.expr_core`, with the bytes identified by `emits_det`. -/
theorem decodeModule_outputBytes_mem :
    (Binary.outputBytes (oneFuncMemOut 1 (some 2) memBody) >>= fun b =>
        (Silmaril.Wasm.Binary.Core.Decode.decodeModule b).mapError toString) =
      .ok (memMod 1 (some 2)
        [.localGet ⟨0⟩, .intLoad .i32 none ⟨0⟩ ⟨⟨2, by decide⟩, 8⟩,
          .localGet ⟨1⟩,
          .intBinOp .i32 .add]) := by
  obtain ⟨b, he, hg⟩ := Binary.CoreGrammar.expr_core (F := Silmaril.Wasm.Binary.Core.Forms.all)
    (l := memBody) (by decide) rfl
  rw [emits_det he emits_memBody] at hg
  exact decodeModule_outputBytes_oneFuncMemOut 1 (some 2) emits_memBody (by kernel_rfl)
    (by kernel_rfl) (by rw [show (codeContent memBb).length = 12 by kernel_rfl]; decide) hg
    (by simp [Silmaril.Wasm.Binary.Core.Expr.dataIdxs,
      Silmaril.Wasm.Binary.Core.Instr.dataIdxs])

end Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.Tests
