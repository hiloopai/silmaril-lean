module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Defs
public import Silmaril.Wasm.Binaryen.Exe.EncodeSound

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Exe

/-- The certified signed LEB encoder for an i32 literal uses at most five bytes.

This uses the width-indexed binary grammar's inductive length theorem and the
encoder soundness theorem. It does not unfold the production `encS`. -/
theorem encS_i32_length_le (b : BitVec 32) : (encS b.toInt).length ≤ 5 := by
  have hs : Binary.SN 32 (encS b.toInt) b.toInt :=
    encS_sound (N := 32) (BitVec.le_toInt b) BitVec.toInt_lt (by decide)
  have hl := Binary.SN.length_le (by decide) hs
  norm_num at hl ⊢
  exact hl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
