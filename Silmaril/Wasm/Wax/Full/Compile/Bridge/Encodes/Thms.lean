module

public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Opcode.Thms
public import Silmaril.Wasm.Binary.Core.Instructions
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Bridge.Bytes

@[expose] public section

/-! # Wax full lowering, T7: the Wax encoder's bytes are in the Core binary grammar

The first **unconditional** byte-level results of the bridge. They are not checked per
run: for every opcode-only instruction family, whatever bytes the Wax instruction encoder
(`Full.Binary.instrBytes`) writes satisfy the SpecTec-transcribed Core grammar
`Binary.Core.Instr` at the instruction's Core projection. This holds for every set of
encoding forms `F`.

The LEB128 link: the Wax writer's `uleb` is `Binaryen.Exe.encU` (`uleb_eq_encU`), so
`encU_sound` gives `U32`. Instructions with immediates, structured instructions and the
module writer are the next steps toward `Full.Binary.moduleBytes t = .ok b →
Binary.Core.Encodes b.data.toList m`. Until then that property is established per run by
`encodeChecked` (`Codec.Thms`), which by decoder exactness is an equivalent check.
-/

namespace Silmaril.Wasm.Wax.Full.Bridge

open Full.Binary (instrBytes uleb)

/-- The Wax writer's unsigned LEB128 is the certified encoder's. -/
theorem uleb_eq_encU (n : Nat) : uleb n = Binaryen.Exe.encU n :=
  Proofs.Wasm.Wax.Full.Compile.Bridge.Bytes.uleb_eq_encU n

theorem uleb_U32 {n : Nat} (h : n < 2 ^ 32) : Binary.U32 (uleb n) n :=
  Proofs.Wasm.Wax.Full.Compile.Bridge.Bytes.uleb_U32 h

theorem unOp_encodes {F : Binary.Core.Forms} {op : Target.NumOp Target.IntUnOp Target.FloatUnOp}
    {bs : List UInt8} {i : Wasm.Instr} (hb : instrBytes (.unOp op) = .ok bs)
    (hi : toCoreUnOp op = .ok i) : Binary.Core.Instr F bs i :=
  Proofs.Wasm.Wax.Full.Compile.Bridge.Bytes.unOp_encodes hb hi

theorem binOp_encodes {F : Binary.Core.Forms} {op : Target.NumOp Target.IntBinOp Target.FloatBinOp}
    {bs : List UInt8} (hb : instrBytes (.binOp op) = .ok bs) :
    Binary.Core.Instr F bs (toCoreBinOp op) :=
  Proofs.Wasm.Wax.Full.Compile.Bridge.Bytes.binOp_encodes hb

theorem vecUnOp_encodes {F : Binary.Core.Forms} {op : Target.VecUnOp} {bs : List UInt8}
    {i : Wasm.Instr} (hb : instrBytes (.vecUnOp op) = .ok bs) (hi : toCoreVecUn op = .ok i) :
    Binary.Core.Instr F bs i :=
  Proofs.Wasm.Wax.Full.Compile.Bridge.Bytes.vecUnOp_encodes hb hi

theorem vecBinOp_encodes {F : Binary.Core.Forms} {op : Target.VecBinOp} {bs : List UInt8}
    {i : Wasm.Instr} (hb : instrBytes (.vecBinOp op) = .ok bs) (hi : toCoreVecBin op = .ok i) :
    Binary.Core.Instr F bs i :=
  Proofs.Wasm.Wax.Full.Compile.Bridge.Bytes.vecBinOp_encodes hb hi

theorem vecTernOp_encodes {F : Binary.Core.Forms} {op : Target.VecTernOp} {bs : List UInt8}
    {i : Wasm.Instr} (hb : instrBytes (.vecTernOp op) = .ok bs) (hi : toCoreVecTern op = .ok i) :
    Binary.Core.Instr F bs i :=
  Proofs.Wasm.Wax.Full.Compile.Bridge.Bytes.vecTernOp_encodes hb hi

theorem vecTest_encodes {F : Binary.Core.Forms} {op : Target.VecTestOp} {bs : List UInt8}
    {i : Wasm.Instr} (hb : instrBytes (.vecTest op) = .ok bs) (hi : toCoreVecTest op = .ok i) :
    Binary.Core.Instr F bs i :=
  Proofs.Wasm.Wax.Full.Compile.Bridge.Bytes.vecTest_encodes hb hi

theorem vecShift_encodes {F : Binary.Core.Forms} {op : Target.VecShiftOp} {bs : List UInt8}
    {i : Wasm.Instr} (hb : instrBytes (.vecShift op) = .ok bs) (hi : toCoreVecShift op = .ok i) :
    Binary.Core.Instr F bs i :=
  Proofs.Wasm.Wax.Full.Compile.Bridge.Bytes.vecShift_encodes hb hi

theorem vecBitmask_encodes {F : Binary.Core.Forms} {op : Target.VecShape} {bs : List UInt8}
    {i : Wasm.Instr} (hb : instrBytes (.vecBitmask op) = .ok bs) (hi : toCoreVecBitmask op = .ok i) :
    Binary.Core.Instr F bs i :=
  Proofs.Wasm.Wax.Full.Compile.Bridge.Bytes.vecBitmask_encodes hb hi

end Silmaril.Wasm.Wax.Full.Bridge
