module

public import Silmaril.X86.PureLeaf.SqliteBatchA.Defs
import Silmaril.X86.Ext.Lemmas

public section

namespace Silmaril.Proofs.X86.PureLeaf.SqliteBatchA

open Silmaril.X86
open Silmaril.X86.PureLeaf (FunctionObject finishRegisters)
open Silmaril.X86.PureLeaf.SqliteBatchA

private theorem mask_toNat (x : BitVec 32) :
    (x &&& 8191#32).toNat = x.toNat % 8192 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 13

private theorem mask_toInt (x : BitVec 32) :
    (x &&& 8191#32).toInt = ↑(x.toNat % 8192) := by
  have small := Nat.mod_lt x.toNat (by decide : 0 < 8192)
  rw [BitVec.toInt_eq_toNat_of_lt, mask_toNat]
  rw [mask_toNat]
  omega

private theorem walNextHash_value (x : BitVec 32) (h : x.toInt < 2147483647) :
    ((x + 1) &&& 8191#32).toInt = (x.toInt + 1) % 8192 := by
  have hl := x.le_toInt
  have sum : (x + 1).toInt = x.toInt + 1 := by
    rw [BitVec.toInt_add]
    change Int.bmod (x.toInt + 1) (2^32) = x.toInt + 1
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [mask_toInt, Int.natCast_emod, ← BitVec.toInt_emod_two_pow, sum]
  exact Int.emod_emod_of_dvd _ (by decide : (8192 : Int) ∣ 2^32)

private theorem walHash_value (x : BitVec 32) :
    ((x * 383) &&& 8191#32).toInt = ↑((x.toNat * 383) % 8192) := by
  rw [mask_toInt, BitVec.toNat_mul]
  rw [Nat.mod_mod_of_dvd _ (by decide : 8192 ∣ 2^32)]
  rfl

private theorem signedMulShift_value (x factor : BitVec 32) (count : Nat)
    (h : fitsInt32 (x.toInt * factor.toInt)) :
    ((x * factor).sshiftRight count).toInt = (x.toInt * factor.toInt) / (2 ^ count) := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toInt_mul]
  rw [Int.bmod_eq_of_le (by exact h.1) (by exact h.2), Int.natCast_pow]
  rfl

theorem result_eq_sourceValue (t : Target) (x : BitVec 32) (h : t.domain x) :
    (t.program.result x).toInt = t.sourceValue x := by
  cases t with
  | walNextHash => exact walNextHash_value x h
  | walHash => exact walHash_value x
  | pwr10to2 => exact signedMulShift_value x 108853 15 h
  | pwr2to10 => exact signedMulShift_value x 78913 18 h

private def advance (s : State) (len : Nat) (v : BitVec 32) (flags : Flags) : State :=
  { s.write .rax (v.setWidth 64) with rip := s.rip + BitVec.ofNat 64 len, flags := flags }

private theorem exec_init (op : Init) (m : MState) :
    let x := (m.core.read .rdi).setWidth 32
    Ext9.exec op.form.1 m.core m.memory op.form.2 =
      .ok (advance m.core op.form.2 (op.value x) (op.flags x m.core.flags)) m.memory := by
  cases op with
  | addOne =>
    have low (a : Word) : (a + 1#64).setWidth 32 = a.setWidth 32 + 1#32 :=
      BitVec.setWidth_add _ _ (by decide)
    simp [Init.form, Init.value, Init.flags, Ext9.exec, Ext8.exec, Ext.exec, Ext.retire,
      Ext.Sz.write, Ext.Mem.addr, Ext.Mem.ofReg, Ext.Base.value, advance, low]
  | imul factor =>
    simp [Init.form, Init.value, Init.flags, Ext9.exec, Ext9.execNew, Ext.readRM,
      Ext.Sz.read, Ext.Sz.write, Ext.retire, advance]
    rfl

private theorem exec_finish (op : Finish) (m : MState) :
    let x := (m.core.read .rax).setWidth 32
    Ext9.exec op.form.1 m.core m.memory op.form.2 =
      .ok (advance m.core op.form.2 (op.value x) (op.flags x m.core.flags)) m.memory := by
  cases op with
  | mask => rfl
  | sar count => rfl

theorem check_sound {f : FunctionObject} {t : Target} (h : check f t = true) :
    Correct f t := by
  intro bias m exit ha hd
  let p := t.program
  let n := p.init.form.2
  let k := p.tail.form.2
  let base := BitVec.ofNat 64 (bias + f.region.base)
  let bytes := f.region.bytes
  let x := (m.core.read .rdi).setWidth 32
  let m₁ : MState :=
    ⟨advance m.core n (p.init.value x) (p.init.flags x m.core.flags), m.memory⟩
  let m₂ : MState :=
    ⟨advance m₁.core k (p.result x) (p.flags x m.core.flags), m.memory⟩
  let final := finishRegisters m exit m₂.core
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_, size⟩, dec₁⟩, dec₂⟩, decRet⟩ := h
  have rip₁ : m₁.core.rip = base + BitVec.ofNat 64 n := by
    simp [m₁, advance, ha.rip, base]
  have rip₂ : m₂.core.rip = base + BitVec.ofNat 64 (n + k) := by
    change m₁.core.rip + BitVec.ofNat 64 k = _
    rw [rip₁, BitVec.ofNat_add, BitVec.add_assoc]
  have sp₁ : m₁.core.read .rsp = m.core.read .rsp := by
    exact State.read_write_other m.core .rax .rsp ((p.init.value x).setWidth 64) (by decide)
  have sp₂ : m₂.core.read .rsp = m.core.read .rsp := by
    exact (State.read_write_other m₁.core .rax .rsp ((p.result x).setWidth 64) (by decide)).trans sp₁
  have val₁ : (m₁.core.read .rax).setWidth 32 = p.init.value x := by
    exact (congrArg (BitVec.setWidth 32)
      (State.read_write_same m.core .rax ((p.init.value x).setWidth 64))).trans (by simp)
  have step₁ : Open9.step m = some m₁ :=
    Open9.step_of_listed ha.loaded (by simpa using ha.rip)
      (show 0 + n ≤ bytes.length by change bytes.length = n + k + 1 at size; omega)
      dec₁ (exec_init p.init m)
  have step₂ : Open9.step m₁ = some m₂ := by
    have he := exec_finish p.tail m₁
    dsimp only at he
    rw [val₁] at he
    exact Open9.step_of_listed ha.loaded rip₁
      (show n + k ≤ bytes.length by change bytes.length = n + k + 1 at size; omega)
      dec₂ he
  have stepRet : Open9.step m₂ = some final := by
    refine Open9.step_of_listed ha.loaded rip₂ (Nat.le_of_eq size.symm) decRet ?_
    change Ext.exec .ret m₂.core m₂.memory = .ok final.core final.memory
    have slot : m₂.memory.readBytes (m.core.read .rsp).toNat 8 =
        some (Silmaril.Machine.LittleEndian.encodeWords [exit]) := ha.call.returnSlot
    simp [Ext.exec, popWord, slot, finishRegisters, final, sp₂]
    rfl
  have noReturn (s : MState) (hs : s.core.read .rsp = m.core.read .rsp) :
      ¬ FnContract.Returned Open9.isa m s :=
    FnContract.not_returned_of_below (show FnContract.Below Open9.isa m s by
      change (s.core.read .rsp).toNat ≤ (m.core.read .rsp).toNat; rw [hs])
      (Nat.lt_trans ha.call.stackFits (by decide))
  have rax : final.core.read .rax = (p.result x).setWidth 64 := by
    calc
      _ = m₂.core.read .rax :=
        State.read_write_other m₂.core .rsp .rax (m.core.read .rsp + 8#64) (by decide)
      _ = _ := State.read_write_same m₁.core .rax ((p.result x).setWidth 64)
  have rsp : final.core.read .rsp = m.core.read .rsp + 8 := by
    exact State.read_write_same m₂.core .rsp (m.core.read .rsp + 8#64)
  refine ⟨final, ?_, ⟨?_, ?_⟩, ?_⟩
  · simp [Machine.Execution.run, step₁, step₂, stepRet]
  · exact .step (noReturn m rfl) step₁
      (.step (noReturn m₁ sp₁) step₂ (.step (noReturn m₂ sp₂) stepRet (.refl _)))
  · exact ⟨FnContract.retOf_of_readBytes ha.call.returnSlot |>.symm, rsp⟩
  · refine ⟨?_, rax, rfl, rsp, ?_, rfl, rfl, rfl⟩
    · rw [rax, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
      exact result_eq_sourceValue t x hd
    · intro r hr₁ hr₂
      calc
        _ = m₂.core.read r := State.read_write_other m₂.core .rsp r _ hr₂
        _ = m₁.core.read r := State.read_write_other m₁.core .rax r _ hr₁
        _ = _ := State.read_write_other m.core .rax r _ hr₁

end Silmaril.Proofs.X86.PureLeaf.SqliteBatchA
