module

import Silmaril.Wasm.Wax.Full.Decompile.Param.DEncode.Thms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.DEncodeTests

open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-! ## The representative `dRep` (one declared local) -/

/-- The write `x_2 = x_0 + x_1` costs `instrBound (x_0 + x_1) + 6 = 11`, the read `6`. -/
example : dBound dRep = 17 := by decide

example : dBound dRep + 14 < 2 ^ 32 := by decide

example : dRep.nl ≤ Silmaril.Wasm.Binary.Core.Decode.maxLocals := by decide

/-- The representative's encoder output: the code entry is `13` bytes, locals `[1, 1, 0x7F]`
(one group of one `i32`), then `local.get 0; local.get 1; i32.add; local.set 2; local.get 2;
end`. -/
def dRepBytes : List UInt8 :=
  [0, 97, 115, 109, 1, 0, 0, 0, 1, 7, 1, 96, 2, 127, 127, 1, 127, 3, 2, 1, 0, 7, 7, 1, 3, 114,
   117, 110, 0, 0, 10, 15, 1, 13, 1, 1, 127, 32, 0, 32, 1, 106, 33, 2, 32, 2, 11]

theorem dRep_encodeModule_toOption : (encodeModule? (dMod dRep)).toOption = some dRepBytes := by
  decide +kernel

theorem dRep_encodeModule : encodeModule? (dMod dRep) = .ok dRepBytes := by
  have h := dRep_encodeModule_toOption
  cases he : encodeModule? (dMod dRep) with
  | error e => rw [he] at h; cases h
  | ok bs => rw [he] at h; cases h; rfl

/-- **Representative, bytes:** production `decompileBytes` on `dRepBytes` gives the expected
AST, with no hypotheses. -/
theorem dRep_decompileBytes :
    Convert.decompileBytes ⟨dRepBytes.toArray⟩ = .ok (xtreesAstL [("run", dRep.toX)]) :=
  decompileBytes_of_encoded_decompile (decompile_d dRep)
    (dMod_withinLocalsLimit dRep (by decide)) dRep_encodeModule

/-! ## Empty locals -/

/-- `run(x_0: i64, x_1: i64) -> i64 { x_1 = x_0 * x_1; x_1; }`: no declared locals. -/
def dEmpty : DFn where
  t := .i64
  nl := 0
  ws := [(⟨1, by decide⟩, .bin .mul (.param 0) (.param 1))]
  r := ⟨1, by decide⟩
  bounded := by decide
  readAfterWrite := Or.inl (by decide)

example : encLocals (List.replicate dEmpty.nl (.num (.int dEmpty.t))) = .ok [0] :=
  encLocals_replicate_zero _

theorem dEmpty_encode_decompileBytes :
    ∃ bs, encodeModule? (dMod dEmpty) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (xtreesAstL [("run", dEmpty.toX)]) :=
  dMod_encode_decompileBytes dEmpty (by decide) (by decide)

end Silmaril.Wasm.Wax.Full.Decompile.Param.DEncodeTests
