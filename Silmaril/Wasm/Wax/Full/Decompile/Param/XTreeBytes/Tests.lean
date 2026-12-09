module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeBytes.Thms

/-! # Kernel-checked representatives: exact encoder bytes of `callTeeFns` and `unaryFns`, decompiled -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeBytesTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

def callTeeBytes : List UInt8 :=
  [0, 97, 115, 109, 1, 0, 0, 0, 1, 17, 3, 96, 2, 127, 127, 1, 127, 96, 1, 127, 1, 127, 96, 1, 127,
   1, 127, 3, 4, 3, 0, 1, 2, 7, 13, 3, 1, 103, 0, 0, 1, 97, 0, 1, 1, 99, 0, 2, 10, 49, 3, 7, 0, 32,
   0, 32, 1, 106, 11, 22, 1, 2, 127, 32, 0, 34, 2, 65, 1, 16, 0, 33, 1, 32, 1, 34, 0, 32, 2, 16, 0,
   11, 16, 1, 1, 127, 2, 127, 32, 0, 34, 1, 16, 2, 11, 32, 1, 106, 11]

def unaryBytes : List UInt8 :=
  [0, 97, 115, 109, 1, 0, 0, 0, 1, 17, 3, 96, 2, 127, 127, 1, 127, 96, 1, 126, 1, 126, 96, 1, 127,
   1, 127, 3, 4, 3, 0, 1, 2, 7, 13, 3, 1, 103, 0, 0, 1, 97, 0, 1, 1, 99, 0, 2, 10, 43, 3, 7, 0, 32,
   0, 32, 1, 106, 11, 15, 1, 1, 126, 32, 0, 196, 121, 33, 1, 32, 0, 34, 1, 123, 11, 17, 1, 1, 127,
   32, 0, 34, 1, 65, 3, 16, 0, 104, 33, 1, 32, 1, 11]

theorem callTee_bytes_toOption :
    (Silmaril.Wasm.Binaryen.Exe.encodeModule? (xtreesModL callTeeFns)).toOption =
      some callTeeBytes := by
  decide +kernel

theorem unary_bytes_toOption :
    (Silmaril.Wasm.Binaryen.Exe.encodeModule? (xtreesModL unaryFns)).toOption =
      some unaryBytes := by
  decide +kernel

theorem ok_of_toOption {bs : List UInt8} {e : Except String (List UInt8)}
    (h : e.toOption = some bs) : e = .ok bs := by
  cases e with
  | error _ => cases h
  | ok b => cases h; rfl

/-- **`callTeeFns`:** its exact encoder bytes decompile to its AST. -/
theorem callTee_decompileBytes :
    Convert.decompileBytes ⟨callTeeBytes.toArray⟩ = .ok (xtreesAstL callTeeFns) := by
  obtain ⟨bs, he, hd⟩ := xtreesModL_encode_decompileBytes callTeeFns
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [ok_of_toOption callTee_bytes_toOption] at he
  cases he; exact hd

/-- **`unaryFns`:** its exact encoder bytes decompile to its AST. -/
theorem unary_decompileBytes :
    Convert.decompileBytes ⟨unaryBytes.toArray⟩ = .ok (xtreesAstL unaryFns) := by
  obtain ⟨bs, he, hd⟩ := xtreesModL_encode_decompileBytes unaryFns
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [ok_of_toOption unary_bytes_toOption] at he
  cases he; exact hd

end Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeBytesTests
