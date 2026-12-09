module

public import Silmaril.Wasm.Binaryen.Exe.EncodeGlobalsThms
public import Silmaril.Wasm.Binaryen.Exe.EncodeSound
public import Silmaril.Wasm.Binary.Core.Readback.Thms
public import Silmaril.Wasm.Verify.Kernel.Defs

/-! # A module with one immutable `i32` global

`globalMod` has one immutable `i32` global initialized to `42`, one function `() → i32` whose
body is `global.get 0`, exported as `"run"`. Its production bytes (`globalMod_bytes`) decode
back to it with the production Core decoder (`globalMod_decode`, by the kernel). -/

namespace Silmaril.Wasm.Binaryen.Exe.EncodeGlobalsTests

open Silmaril.Wasm

/-! ## Header statements on concrete values -/

example : encIntType .i32 = 0x7F ∧ encIntType .i64 = 0x7E ∧ encFloatType .f32 = 0x7D ∧
    encFloatType .f64 = 0x7C ∧ encMut .const = 0x00 ∧ encMut .var = 0x01 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example : encGlobal ⟨⟨.const, .num (.int .i32)⟩, [.intConst .i32 42]⟩ =
    .ok ([0x7F, 0x00] ++ ([0x41] ++ encS (42 : BitVec 32).toInt ++ [0x0B])) :=
  encGlobal_int .const .i32 _ _ (encExpr_i32Const 42)

/-- Decoder side: the encoder's bytes for a global are in the grammar (`encGlobal_sound`), and
the decoder reads them back (`readGlobal_complete`). -/
example (mu : Mutability) (b : BitVec 64) :
    Binary.Core.Decode.ReadsBack Binary.Core.Decode.readGlobal
      ([encIntType .i64, encMut mu] ++ ([0x42] ++ encS b.toInt ++ [0x0B]))
      ⟨⟨mu, .num (.int .i64)⟩, [.intConst .i64 b]⟩ :=
  Binary.Core.Decode.readGlobal_complete
    (encGlobal_sound (encGlobal_int mu .i64 _ _ (encExpr_i64Const b)))

/-! ## The representative module -/

def globalMod : Module where
  types := [⟨[⟨true, [], .func ⟨[], [.num (.int .i32)]⟩⟩]⟩]
  globals := [⟨⟨.const, .num (.int .i32)⟩, [.intConst .i32 42]⟩]
  funcs := [⟨⟨0⟩, [], [.globalGet ⟨0⟩]⟩]
  exports := [⟨"run", .func ⟨0⟩⟩]

def globalModBytes : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,
   1, 5, 1, 0x60, 0, 1, 0x7F,
   3, 2, 1, 0,
   6, 6, 1, 0x7F, 0x00, 0x41, 42, 0x0B,
   7, 7, 1, 3, 0x72, 0x75, 0x6E, 0x00, 0,
   10, 6, 1, 4, 0, 0x23, 0, 0x0B]

theorem globalMod_bytes : (encodeModule? globalMod).toOption = some globalModBytes := by
  decide +kernel

theorem globalMod_decode :
    Binary.Core.Decode.decodeModule ⟨globalModBytes.toArray⟩ = .ok globalMod := by
  kernel_rfl

theorem globalMod_withinLocalsLimit : Binary.Core.WithinLocalsLimit globalMod := by
  intro f hf
  simp [globalMod] at hf
  subst hf
  decide

end Silmaril.Wasm.Binaryen.Exe.EncodeGlobalsTests
