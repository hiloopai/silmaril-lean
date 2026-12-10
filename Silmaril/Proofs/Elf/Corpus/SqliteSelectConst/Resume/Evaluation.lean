module

public import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume.Memory
public import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Values

@[expose] public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume

open Silmaril.Elf.Corpus.SqliteSelectConst
open Silmaril.Elf.Corpus.SqliteSelectConst.Resume
open Silmaril.Process.Mt.X86 (XCfg)
open Silmaril.Process (Memory)
open Silmaril.Process.Mt (le decLE)
open Silmaril.X86

/-- SQLite tests the high byte of the Mem flags independently. -/
theorem high_byte (w : Word) : (le 2 w).drop 1 = le 1 (w >>> 8) := by
  simp [le, List.range_succ]

theorem ext_decode_mt (n : Nat) (word : Word) :
    Ext.leValue (le n word) = word.toNat % 2 ^ (8 * n) := by
  rw [mt_le_eq, Ext.leValue_leBytes]

attribute [scoped cbv_opaque] Memory.install Std.ExtHashMap.emptyWithCapacity install
attribute [scoped cbv_opaque] Nat.div Nat.mod Nat.shiftRight
attribute [scoped cbv_opaque] le Ext.leBytes Ext.leValue decLE
attribute [scoped cbv_eval] get_install read_install get_spans get_empty
attribute [scoped cbv_eval] length_mt_le Ext.length_leBytes take_mt_le take_leBytes decode_le
attribute [scoped cbv_eval] List.drop_zero high_byte
attribute [scoped cbv_eval] Ext.leValue_leBytes decode_ext_le ext_decode_mt
attribute [scoped cbv_eval] Ext.leValue.eq_1 Ext.leValue.eq_2 decLE.eq_1 decLE.eq_2
attribute [scoped cbv_eval] BitVec.xor_self Nat.xor_self

attribute [scoped cbv_opaque] frame backing Std.ExtHashMap.filter
attribute [scoped cbv_eval] read_backing get_backing frame_install frame_backing

def cell (k : Int32) : Word :=
  ((x86Word (operand k)).setWidth 32).signExtend 64

theorem cell_eq (k : Int32) : le 8 k.toInt64.toBitVec = Ext.leBytes (cell k) 8 := by
  simp [cell, operand, ← mt_le_eq, x86Word_eq_unpack, unpack_le, Int32.toInt64, Int64.toBitVec]

theorem yield_eq (more : Bool) (k : Int32) :
    yielded more k = { (binaryEncoding k).1 with stmtPC := some (if more then 6 else 3) } := by
  rw [binary_encoding]; rfl

theorem done_eq (k : Int32) :
    Observation.expected k 101 3 0 =
      { Observation.expected k 101 3 0 with rowValue := some (unpack (le 8 k.toInt64.toBitVec)) } := by
  simp [Observation.expected, unpack_le]

def post (P : XCfg Unit → Prop) : Option (XCfg Unit) → Prop
  | none => False
  | some c => P c

def rowPost (b : Int32) (more : Bool) (k : Int32) (n : Word) :=
  post (fun c => observeCall c = yielded more k ∧ Saved b more k n c)

def donePost (k : Int32) :=
  post (fun c => observeCall c = Observation.expected k 101 3 0)

theorem post_exists {P : XCfg Unit → Prop} {o : Option (XCfg Unit)} (h : post P o) :
    ∃ c, o = some c ∧ P c := by
  cases o with
  | none => contradiction
  | some c => exact ⟨c, rfl, h⟩

end Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume
