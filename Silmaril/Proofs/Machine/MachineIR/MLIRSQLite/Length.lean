module

public import Silmaril.Machine.MachineIR.MLIRSQLite.Defs
public import Silmaril.Machine.Region.X86.SqliteStrLength.Thms
public import Silmaril.SSA.MLIR.SQLite.Thms

public section
namespace Silmaril.Machine.MachineIR.MLIRSQLite.Proofs

open Silmaril.X86
open Silmaril.SSA.SimpleProfiles
open Silmaril.SSA.SQLite

private theorem le_map (bs : List UInt8) :
    Ext.leValue (bs.map UInt8.toBitVec) = KBytes.leVal bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons, Ext.leValue, KBytes.leVal, ih]; rfl

theorem read_word {m g h t p off} (hr : Readable m g h t p off) :
    Ext.loadN m (p + BitVec.ofNat 64 off) (byteCount t) =
      some ((load h t (p.toNat + off)).setWidth 64) := by
  have hp := hr.1.2.1
  have hk : 0 < byteCount t := by cases t <;> decide
  have ho : off < 2^64 := by omega
  have hb : p.toNat + off < 2^64 := by omega
  have ha : (p + BitVec.ofNat 64 off).toNat = p.toNat + off := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt hb]
  let bs := bytes h (window t p off)
  have count : (bs.map UInt8.toBitVec).length = byteCount t := by simp [bs, bytes, window]
  have bits : 8 * byteCount t = t.width := by cases t <;> decide
  have fit : KBytes.leVal bs < 2^t.width := by
    simpa only [le_map, count, bits] using Ext.leValue_lt (bs.map UInt8.toBitVec)
  rw [Ext.loadN, ha, hr.2, Option.map_some, le_map]
  change some (BitVec.ofNat 64 (KBytes.leVal bs)) =
    some ((BitVec.ofNat t.width (KBytes.leVal bs)).setWidth 64)
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]

open Silmaril.Machine.Region.X86.SqliteStrLength
open Silmaril.SSA.LambdaRTL

theorem length_return {s : MState} (g : Grants) (h : Heap)
    (image : Ext.Loaded s.memory s.core.rip code) (stack : ReturnSlot s)
    (data : pointer s ≠ 0#64 → Readable s.memory g h .i32 (pointer s) 24) :
    ∃ t, FnContract.FirstReturn Open.isa s t ∧ t.memory = s.memory ∧
      (MLIR.SQLite.run MLIR.SQLite.strLength 3 (.cons (pointer s) .nil)).runMem g h =
        some (some (.cons ((t.core.read .rax).setWidth 32) .nil), h) := by
  have ready : DataReady s := fun hn => ⟨_, read_word (data hn)⟩
  obtain ⟨t, ret, _, _, _, _, _, _, _, _, _, observed, frame⟩ := bridge_exists image stack ready
  refine ⟨t, ret, frame, ?_⟩
  rw [MLIR.SQLite.strLength_ssa (pointer s) 0, length_tree]
  by_cases hn : pointer s = 0#64
  · have zero : t.core.read .rax = 0#64 := by
      simpa [CFG.run, graph, CFG.Body.exec, CFG.Term.exec, CFG.jump, model,
        Silmaril.SSA.LambdaRTL.Op.eval, Val.eval, entryStore, upd, obs, hn] using observed.symm
    erw [sqlite3_str_length, ite_eq_left hn, zero]
    rfl
  · let v : BitVec 32 := load h .i32 ((pointer s).toNat + 24)
    have fieldRead : field s.memory (pointer s) = some (v.setWidth 64) := read_word (data hn)
    have reg : t.core.read .rax = zeroExtendLength (v.setWidth 64) := by
      simpa [CFG.run, graph, CFG.Body.exec, CFG.Term.exec, CFG.jump, model,
        Silmaril.SSA.LambdaRTL.Op.eval, Val.eval, entryStore, upd, obs, hn, fieldRead] using observed.symm
    erw [sqlite3_str_length, ite_eq_right hn, reg]
    simp only [readField, Tree.bind, Tree.runMem, ite_eq_left (data hn).1]
    have bits : (zeroExtendLength (v.setWidth 64)).setWidth 32 = v := by
      simp [zeroExtendLength]
    rw [bits]

end Silmaril.Machine.MachineIR.MLIRSQLite.Proofs
