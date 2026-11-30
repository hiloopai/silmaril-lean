module

public import Silmaril.X86.PureLeaf.CFG.Thms
import Init.Omega

@[expose] public section

namespace Silmaril.Tools.SqlitePure

open Silmaril.X86 (State Flags)
open Silmaril.X86.Ext (Cond eval_subFlagsN)
open Silmaril.X86.PureLeaf (RegisterOp WriteReg32)
open Silmaril.X86.PureLeaf.CFG

def lowBusy (x : Nat) : Bool := x == 4 || x == 11 || x == 13 || x == 16 || x == 37

/-- Linux x86-64 errno values for the specialization with SQLITE_IOERR_LOCK
as the default. The input is the low i32 from EDI, including negative values. -/
def posixErrorResult (errno : BitVec 32) : BitVec 32 :=
  if lowBusy errno.toNat || errno.toNat == 110 then 5
  else if errno.toNat == 1 then 3 else 3850

private theorem mask6 (x : BitVec 6) :
    (0x2000012810#64).getLsbD x.toNat = lowBusy x.toNat := by
  revert x
  decide +kernel

private theorem posix_mask {x : BitVec 32} (bounded : x.toNat ≤ 37) :
    (0x2000012810#64).getLsbD (x.toNat % 64) = lowBusy x.toNat := by
  have h : x.toNat % 64 = x.toNat := Nat.mod_eq_of_lt (by omega)
  simpa [BitVec.toNat_setWidth, h] using
    mask6 (x.setWidth 6)

/-- The exact checked IR used by the two byte-identical Clang slices. -/
def posixErrorIR : Program := [
  ⟨0, 5, 15, .unknown, .op (.registers (.move32 .eax 5))⟩,
  ⟨5, 3, 14, .unknown, .op (.registers (.cmpImm8 .rdi 37))⟩,
  ⟨8, 2, 13, .comparison, .branch .a 41⟩,
  ⟨10, 2, 12, .comparison, .op (.registers (.copy32 .ecx .rdi))⟩,
  ⟨12, 10, 11, .comparison, .op (.registers (.move64 .edx 0x2000012810))⟩,
  ⟨22, 4, 10, .comparison, .op (.bitTest64 .rdx .rcx)⟩,
  ⟨26, 2, 9, .carry, .branch .ae 29⟩,
  ⟨28, 1, 0, .carry, .ret⟩,
  ⟨29, 4, 8, .carry, .op (.registers (.cmp64Imm8 .rcx 1))⟩,
  ⟨33, 2, 7, .comparison, .branch .ne 41⟩,
  ⟨35, 5, 2, .comparison, .op (.registers (.move32 .eax 3))⟩,
  ⟨40, 1, 1, .comparison, .ret⟩,
  ⟨41, 3, 6, .comparison, .op (.registers (.cmpImm8 .rdi 110))⟩,
  ⟨44, 2, 5, .comparison, .branch .e 28⟩,
  ⟨46, 5, 4, .comparison, .op (.registers (.move32 .eax 3850))⟩,
  ⟨51, 1, 3, .comparison, .ret⟩]

private theorem cmp_one (x : BitVec 32) : (x.setWidth 64 == 1#64) = (x.toNat == 1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  rw [← BitVec.toNat_inj, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]
  rfl

private theorem cmp_timeout (x : BitVec 32) : (x == 110#32) = (x.toNat == 110) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, ← BitVec.toNat_inj]
  rfl

private theorem busy_range {x : Nat} (h : lowBusy x = true) : x ≤ 37 := by
  simp [lowBusy] at h
  omega

private theorem ae_after_bt (bit : Bool) :
    Cond.ae.eval (⟨some bit, none, none, none, none, none⟩ : Flags) = some (!bit) := rfl

theorem posixErrorValue (s : State) (steps : Nat) (result : State)
    (evaluated : posixErrorIR.eval s = some (steps, result)) :
    (result.read .rax).setWidth 32 = posixErrorResult ((s.read .rdi).setWidth 32) := by
  let x := (s.read .rdi).setWidth 32
  change _ = posixErrorResult x
  have hx : (s.read .rdi).setWidth 32 = x := rfl
  have x37 : x.ule 37#32 = decide (x.toNat ≤ 37) := rfl
  by_cases bounded : x.toNat ≤ 37
  · have timeout : x.toNat ≠ 110 := by omega
    have mask := posix_mask bounded
    by_cases busy : lowBusy x.toNat = true
    · simp [posixErrorIR, Program.eval, Program.evalFrom, Program.find, Node.advance,
        Node.fallthrough, Op.eval, RegisterOp.eval, WriteReg32.reg, eval_subFlagsN,
        Cond.afterCmp, ae_after_bt, hx, x37, bounded, mask, busy] at evaluated
      obtain ⟨_, rfl⟩ := evaluated
      simp [posixErrorResult, busy]
    · by_cases perm : x.toNat = 1
      · simp [posixErrorIR, Program.eval, Program.evalFrom, Program.find, Node.advance,
          Node.fallthrough, Op.eval, RegisterOp.eval, WriteReg32.reg, eval_subFlagsN,
          Cond.afterCmp, ae_after_bt, hx, x37, cmp_one, perm] at evaluated
        obtain ⟨_, rfl⟩ := evaluated
        simp [posixErrorResult, perm, lowBusy]
      · simp [posixErrorIR, Program.eval, Program.evalFrom, Program.find, Node.advance,
          Node.fallthrough, Op.eval, RegisterOp.eval, WriteReg32.reg, eval_subFlagsN,
          Cond.afterCmp, ae_after_bt, hx, x37, bounded, mask, busy,
          cmp_one, perm, cmp_timeout, timeout] at evaluated
        obtain ⟨_, rfl⟩ := evaluated
        simp [posixErrorResult, busy, perm, timeout]
  · have busy : lowBusy x.toNat = false :=
      Bool.eq_false_iff.mpr (fun h => bounded (busy_range h))
    by_cases timeout : x.toNat = 110
    · simp [posixErrorIR, Program.eval, Program.evalFrom, Program.find, Node.advance,
        Node.fallthrough, Op.eval, RegisterOp.eval, WriteReg32.reg, eval_subFlagsN,
        Cond.afterCmp, hx, x37, cmp_timeout, timeout] at evaluated
      obtain ⟨_, rfl⟩ := evaluated
      simp [posixErrorResult, timeout]
    · have perm : x.toNat ≠ 1 := by omega
      simp [posixErrorIR, Program.eval, Program.evalFrom, Program.find, Node.advance,
        Node.fallthrough, Op.eval, RegisterOp.eval, WriteReg32.reg, eval_subFlagsN,
        Cond.afterCmp, hx, x37, bounded, cmp_timeout, timeout] at evaluated
      obtain ⟨_, rfl⟩ := evaluated
      simp [posixErrorResult, busy, perm, timeout]

/-- info: 'Silmaril.Tools.SqlitePure.posixErrorValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms posixErrorValue

end Silmaril.Tools.SqlitePure
