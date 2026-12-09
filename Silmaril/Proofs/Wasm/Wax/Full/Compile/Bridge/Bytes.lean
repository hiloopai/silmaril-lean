module

public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Opcode.Thms
public import Silmaril.Wasm.Binaryen.Exe.EncodeBaseSound
public import Silmaril.Wasm.Binary.Core.Instructions
import Mathlib.Tactic.CasesM

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Bridge.Bytes

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Bridge
open Silmaril.Wasm.Wax.Full.Binary (uleb instrBytes)

theorem uleb_eq_encU (n : Nat) : uleb n = Binaryen.Exe.encU n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [Binary.uleb, Binaryen.Exe.encU]
    split <;> rename_i h
    · rfl
    · rw [ih (n / 128) (by omega)]
      congr 1
      simp only [Nat.toUInt8]
      congr 1
      omega

theorem uleb_U32 {n : Nat} (h : n < 2 ^ 32) : Silmaril.Wasm.Binary.U32 (uleb n) n := by
  rw [uleb_eq_encU]; exact Binaryen.Exe.encU_sound h

/-- A `0xFD` prefix opcode with a `u32` sub-opcode is in the Core grammar. -/
theorem prefixFD_encodes {F : Binary.Core.Forms} {n : Nat} {i : Instr}
    (h : Binary.Core.PrefixFDOp n i) (hn : n < 2 ^ 32) :
    Binary.Core.Instr F (0xFD :: uleb n) i :=
  Binary.Core.Instr.prefixFD h (uleb_U32 hn)

theorem PrefixFDOp.lt {n : Nat} {i : Instr} (h : Binary.Core.PrefixFDOp n i) : n < 2 ^ 32 := by
  cases h <;> decide

theorem opcodeAgrees_ok {κ : Type} {c : Option κ} {r : Res Instr} {R : κ → Instr → Prop}
    (h : OpcodeAgrees c r R) {i : Instr} (hi : r = .ok i) : ∃ n, c = some n ∧ R n i := by
  unfold OpcodeAgrees at h
  split at h <;> simp_all

theorem instrBytes_vecUnOp {op : Target.VecUnOp} {n : Nat} (h : Binary.vecUnOpCode op = some n)
    (hn : n < 4294967296) :
    instrBytes (.vecUnOp op) = .ok (0xFD :: uleb n) := by
  simp [hn, instrBytes, Binary.run, Binary.instr, Binary.opt, h, Binary.simd, Binary.byte,
    Binary.u32, Binary.u32?, Binary.bytes]
  rfl

/-- The Wax encoder's bytes for `vecUnOp` are in the Core grammar, at the projection. -/
theorem vecUnOp_encodes {F : Binary.Core.Forms} {op : Target.VecUnOp} {bs : List UInt8} {i : Instr}
    (hb : instrBytes (.vecUnOp op) = .ok bs) (hi : toCoreVecUn op = .ok i) :
    Binary.Core.Instr F bs i := by
  obtain ⟨n, hc, hr⟩ := opcodeAgrees_ok (vecUnOp_opcode op) hi
  rw [instrBytes_vecUnOp hc (PrefixFDOp.lt hr)] at hb
  cases hb
  exact prefixFD_encodes hr (PrefixFDOp.lt hr)

theorem instrBytes_vecBinOp {op : Target.VecBinOp} {n : Nat} (h : Binary.vecBinOpCode op = some n)
    (hn : n < 4294967296) :
    instrBytes (.vecBinOp op) = .ok (0xFD :: uleb n) := by
  simp [hn, instrBytes, Binary.run, Binary.instr, Binary.opt, h, Binary.simd, Binary.byte,
    Binary.u32, Binary.u32?, Binary.bytes]
  rfl

/-- The Wax encoder's bytes for `vecBinOp` are in the Core grammar, at the projection. -/
theorem vecBinOp_encodes {F : Binary.Core.Forms} {op : Target.VecBinOp} {bs : List UInt8} {i : Instr}
    (hb : instrBytes (.vecBinOp op) = .ok bs) (hi : toCoreVecBin op = .ok i) :
    Binary.Core.Instr F bs i := by
  obtain ⟨n, hc, hr⟩ := opcodeAgrees_ok (vecBinOp_opcode op) hi
  rw [instrBytes_vecBinOp hc (PrefixFDOp.lt hr)] at hb
  cases hb
  exact prefixFD_encodes hr (PrefixFDOp.lt hr)

theorem instrBytes_vecTernOp {op : Target.VecTernOp} {n : Nat} (h : Binary.vecTernOpCode op = some n)
    (hn : n < 4294967296) :
    instrBytes (.vecTernOp op) = .ok (0xFD :: uleb n) := by
  simp [hn, instrBytes, Binary.run, Binary.instr, Binary.opt, h, Binary.simd, Binary.byte,
    Binary.u32, Binary.u32?, Binary.bytes]
  rfl

/-- The Wax encoder's bytes for `vecTernOp` are in the Core grammar, at the projection. -/
theorem vecTernOp_encodes {F : Binary.Core.Forms} {op : Target.VecTernOp} {bs : List UInt8} {i : Instr}
    (hb : instrBytes (.vecTernOp op) = .ok bs) (hi : toCoreVecTern op = .ok i) :
    Binary.Core.Instr F bs i := by
  obtain ⟨n, hc, hr⟩ := opcodeAgrees_ok (vecTernOp_opcode op) hi
  rw [instrBytes_vecTernOp hc (PrefixFDOp.lt hr)] at hb
  cases hb
  exact prefixFD_encodes hr (PrefixFDOp.lt hr)

theorem instrBytes_vecTest {op : Target.VecTestOp} {n : Nat} (h : Binary.vecTestCode op = some n)
    (hn : n < 4294967296) :
    instrBytes (.vecTest op) = .ok (0xFD :: uleb n) := by
  simp [hn, instrBytes, Binary.run, Binary.instr, Binary.opt, h, Binary.simd, Binary.byte,
    Binary.u32, Binary.u32?, Binary.bytes]
  rfl

/-- The Wax encoder's bytes for `vecTest` are in the Core grammar, at the projection. -/
theorem vecTest_encodes {F : Binary.Core.Forms} {op : Target.VecTestOp} {bs : List UInt8} {i : Instr}
    (hb : instrBytes (.vecTest op) = .ok bs) (hi : toCoreVecTest op = .ok i) :
    Binary.Core.Instr F bs i := by
  obtain ⟨n, hc, hr⟩ := opcodeAgrees_ok (vecTest_opcode op) hi
  rw [instrBytes_vecTest hc (PrefixFDOp.lt hr)] at hb
  cases hb
  exact prefixFD_encodes hr (PrefixFDOp.lt hr)

theorem instrBytes_vecShift {op : Target.VecShiftOp} {n : Nat} (h : Binary.vecShiftCode op = some n)
    (hn : n < 4294967296) :
    instrBytes (.vecShift op) = .ok (0xFD :: uleb n) := by
  simp [hn, instrBytes, Binary.run, Binary.instr, Binary.opt, h, Binary.simd, Binary.byte,
    Binary.u32, Binary.u32?, Binary.bytes]
  rfl

/-- The Wax encoder's bytes for `vecShift` are in the Core grammar, at the projection. -/
theorem vecShift_encodes {F : Binary.Core.Forms} {op : Target.VecShiftOp} {bs : List UInt8} {i : Instr}
    (hb : instrBytes (.vecShift op) = .ok bs) (hi : toCoreVecShift op = .ok i) :
    Binary.Core.Instr F bs i := by
  obtain ⟨n, hc, hr⟩ := opcodeAgrees_ok (vecShift_opcode op) hi
  rw [instrBytes_vecShift hc (PrefixFDOp.lt hr)] at hb
  cases hb
  exact prefixFD_encodes hr (PrefixFDOp.lt hr)

theorem instrBytes_vecBitmask {op : Target.VecShape} {n : Nat} (h : Binary.vecBitmaskCode op = some n)
    (hn : n < 4294967296) :
    instrBytes (.vecBitmask op) = .ok (0xFD :: uleb n) := by
  simp [hn, instrBytes, Binary.run, Binary.instr, Binary.opt, h, Binary.simd, Binary.byte,
    Binary.u32, Binary.u32?, Binary.bytes]
  rfl

/-- The Wax encoder's bytes for `vecBitmask` are in the Core grammar, at the projection. -/
theorem vecBitmask_encodes {F : Binary.Core.Forms} {op : Target.VecShape} {bs : List UInt8} {i : Instr}
    (hb : instrBytes (.vecBitmask op) = .ok bs) (hi : toCoreVecBitmask op = .ok i) :
    Binary.Core.Instr F bs i := by
  obtain ⟨n, hc, hr⟩ := opcodeAgrees_ok (vecBitmask_opcode op) hi
  rw [instrBytes_vecBitmask hc (PrefixFDOp.lt hr)] at hb
  cases hb
  exact prefixFD_encodes hr (PrefixFDOp.lt hr)

theorem instrBytes_binOp (op : Target.NumOp Target.IntBinOp Target.FloatBinOp) :
    instrBytes (.binOp op) = .ok [(Binary.binOpCode op).toUInt8] := by
  simp [instrBytes, Binary.run, Binary.instr, Binary.byte, Binary.bytes]
  rfl

/-- Scalar binary operators and comparisons: one opcode byte, in the Core grammar. -/
theorem binOp_encodes {F : Binary.Core.Forms} {op : Target.NumOp Target.IntBinOp Target.FloatBinOp}
    {bs : List UInt8} (hb : instrBytes (.binOp op) = .ok bs) :
    Binary.Core.Instr F bs (toCoreBinOp op) := by
  rw [instrBytes_binOp] at hb
  cases hb
  exact .plain (binOp_opcode op)

theorem PrefixFCOp.lt {n : Nat} {i : Instr} (h : Binary.Core.PrefixFCOp n i) : n < 8 := by
  cases h <;> decide

theorem u32_small {n : Nat} (h : n < 128) : Silmaril.Wasm.Binary.U32 [n.toUInt8] n := by
  have := uleb_U32 (n := n) (by omega)
  rw [Binary.uleb] at this
  simpa [h] using this

/-- Scalar unary operators and conversions: one opcode byte, or `0xFC` and a sub-opcode
byte for the saturating truncations, in the Core grammar. -/
theorem unOp_encodes {F : Binary.Core.Forms} {op : Target.NumOp Target.IntUnOp Target.FloatUnOp}
    {bs : List UInt8} {i : Instr} (hb : instrBytes (.unOp op) = .ok bs)
    (hi : toCoreUnOp op = .ok i) : Binary.Core.Instr F bs i := by
  obtain ⟨c, hc, hr⟩ := opcodeAgrees_ok (unOp_opcode op) hi
  rcases c with c | c
  · simp only at hr
    have he : instrBytes (.unOp op) = .ok [c.toUInt8] := by
      simp [instrBytes, Binary.run, Binary.instr, hc, Binary.byte, Binary.bytes]; rfl
    rw [he] at hb
    cases hb
    exact .plain hr
  · simp only at hr
    have he : instrBytes (.unOp op) = .ok [0xFC, c.toUInt8] := by
      simp [instrBytes, Binary.run, Binary.instr, hc, Binary.byte, Binary.bytes]; rfl
    rw [he] at hb
    cases hb
    exact .prefixFC hr (u32_small (by have := PrefixFCOp.lt hr; omega))

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Bridge.Bytes
