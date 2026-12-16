module

public import Silmaril.Machine.MachineIR.Plan.Vector.Defs

public section
namespace Silmaril.Proofs.Machine.MachineIR.Plan.Vector
open Silmaril.Machine.MachineIR Silmaril.Machine.MachineIR.Plan.Vector
open Silmaril.X86 hiding State

private def wrap (s : State) : Sse9.XResult → Result
  | .ok core xmm mem => .ok ⟨{ s.cpu with core, xmm }, mem⟩
  | .dataFault => .error .memory
  | .alignFault => .error .alignment

private theorem vector (d : XReg) (src : Sse9.XRM) (f : Combine) (n : Nat) (s : State) :
    wrap s (Sse9.binop f.eval d src s.cpu.core s.cpu.xmm s.memory (next s n)) =
      (Summary.mk n (.vector d f (legacyInput true src))).eval s := by
  cases src with
  | reg => rfl
  | mem m =>
    simp only [Sse9.binop, Sse9.misaligned, Sse9.readX, Summary.eval, Effect.compute,
      legacyInput, Input.read, Bool.true_and]
    split <;> rename_i h
    · simp only [h, ↓reduceIte]; rfl
    · simp only [h]
      cases Sse9.load128 s.memory (m.addr s.cpu.core (next s n)) <;> rfl

private theorem xor_vector (d : XReg) (src : Sse9.XRM) (n : Nat) (s : State) :
    wrap s (Sse9.binop Combine.xor.eval d src s.cpu.core s.cpu.xmm s.memory (next s n)) =
      (Summary.mk n (simd (.pxor d src))).eval s := by
  rw [vector]
  simp only [simd]
  split
  · subst src
    change Except.ok ((Write.xmm d (s.cpu.xmm d ^^^ s.cpu.xmm d)).commit s n) = _
    rw [BitVec.xor_self]
    rfl
  · rfl

theorem simd_sound (i : Sse9.Instr) (n : Nat) (s : State) :
    (Source.simd i).exec n s = (Summary.mk n (simd i)).eval s := by
  change wrap s (Sse9.exec i s.cpu.core s.cpu.xmm s.memory (next s n)) = _
  cases i with
  | pxor d src | xorps d src => exact xor_vector d src n s
  | punpckldq d src => exact vector d src .interleave32 n s
  | punpcklqdq d src => exact vector d src .interleave64 n s
  | load k d src =>
    cases src with
    | reg => simp only [Sse9.exec, Sse9.misaligned, Bool.and_false]; rfl
    | mem m =>
      simp only [Sse9.exec, Sse9.misaligned, Sse9.readX, Summary.eval, Effect.compute,
        simd, legacyInput, Input.read]
      split <;> rename_i h
      · simp only [h, ↓reduceIte]; rfl
      · simp only [h]
        cases Sse9.load128 s.memory (m.addr s.cpu.core (next s n)) <;> rfl
  | store k dst r =>
    cases dst with
    | reg => rfl
    | mem m =>
      simp only [Sse9.exec, Sse9.misaligned, Summary.eval, Effect.compute, simd]
      split <;> rename_i h
      · simp only [h, ↓reduceIte]; rfl
      · simp only [h]
        cases Sse9.store128 s.memory (m.addr s.cpu.core (next s n)) (s.cpu.xmm r) <;> rfl
  | movToX sz d src =>
    simp only [Sse9.exec, simd, Summary.eval, Effect.compute]
    cases Ext.readRM sz src s.cpu.core s.memory (next s n) <;> rfl
  | movFromX sz dst r =>
    cases dst with
    | reg => rfl
    | mem m =>
      simp only [Sse9.exec, Ext.writeRM, simd, Summary.eval, Effect.compute]
      cases Ext.storeN s.memory (m.addr s.cpu.core (next s n)) sz.bytes
        (((s.cpu.xmm r).setWidth sz.bits).setWidth 64) <;> rfl
  | movqLoad d src =>
    cases src with
    | reg => rfl
    | mem m =>
      simp only [Sse9.exec, simd, Summary.eval, Effect.compute, Ext.readRM, Ext.Sz.bytes,
        Ext.Sz.bits, BitVec.setWidth_eq]
      cases Ext.loadN s.memory (m.addr s.cpu.core (next s n)) 8 <;> rfl
  | movqStore dst r =>
    cases dst with
    | reg => rfl
    | mem m =>
      simp only [Sse9.exec, simd, Summary.eval, Effect.compute, Ext.Sz.bytes,
        Ext.Sz.bits, BitVec.setWidth_eq]
      cases Ext.storeN s.memory (m.addr s.cpu.core (next s n)) 8 ((s.cpu.xmm r).setWidth 64) <;> rfl

end Silmaril.Proofs.Machine.MachineIR.Plan.Vector
