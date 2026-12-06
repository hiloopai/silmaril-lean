module

public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerLit.Defs

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstWitnessBranches

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem positive_intType (b : BitVec 32) (hb : 0 ≤ b.toInt) :
    Elab.Literal.intType (toString b.toInt.toNat) = .number := by
  apply Silmaril.Wasm.Wax.Full.Decompile.Literal.intType_toString_of_le_i32
  have h1 : b.toInt ≤ 2 ^ (32 - 1) - 1 := BitVec.toInt_le
  omega

theorem negative_intType (b : BitVec 32) (hb : b.toInt < 0) :
    Elab.Literal.intType (toString (-b.toInt).toNat) = .number := by
  apply Silmaril.Wasm.Wax.Full.Decompile.Literal.intType_toString_of_le_i32
  have h1 := BitVec.le_toInt (x := b)
  omega

theorem negative_min_magnitude :
    (-((BitVec.ofInt 32 (-2147483648)).toInt)).toNat = 2147483648 := by
  norm_num [BitVec.ofInt, BitVec.toInt]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ConstWitnessBranches
