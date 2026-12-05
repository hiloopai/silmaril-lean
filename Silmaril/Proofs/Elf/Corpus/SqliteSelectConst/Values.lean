module

public import Silmaril.Elf.Corpus.SqliteSelectConst.Execution.Defs
import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Evaluation

@[expose] public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteSelectConst

open Silmaril.Elf.Corpus.SqliteSelectConst
open Silmaril.Process Silmaril.Process.Mt
open Silmaril.X86

def unpack (bytes : List Silmaril.Process.Byte) : Word := BitVec.ofNat 64 (decLE bytes)

def operand (k : Int32) : List Silmaril.Process.Byte := le 4 (k.toBitVec.setWidth 64)

def virtualEncoding (k : Int32) : SqliteObservation × SqliteObservation × SqliteObservation :=
  let cell : Word := ((unpack (operand k)).setWidth 32).signExtend 64
  let value := unpack (le 8 cell)
  (⟨some 100, some 3, some 2, some 0x203038, some value, some 4⟩,
   ⟨some ((value.setWidth 32).setWidth 64), some 3, some 2, some 0x203038, some value, some 4⟩,
   ⟨some 101, some 3, some 3, some 0, some value, some 4⟩)

def x86Word (bs : List Silmaril.Process.Byte) : Word := BitVec.ofNat 64 (Ext.leValue bs)

def copyDword (w : Word) : Word := (w.setWidth 32).setWidth 64

def binaryEncoding (k : Int32) : Observation × Observation × Observation :=
  let cell := Ext.leBytes (((x86Word (operand k)).setWidth 32).signExtend 64) 8
  let value := unpack cell
  let column := copyDword (copyDword (copyDword (x86Word (cell.take 4))))
  let atReturn (ret state address : Word) : Observation :=
    ⟨some ret, some callerReturn, some (entryStack + 8), some (List.replicate 6 0),
     some 3, some state, some address, some value, some 4⟩
  (atReturn 100 2 0x203038, atReturn column 2 0x203038, atReturn 101 3 0)

theorem length_mt_le (n : Nat) (v : Word) : (le n v).length = n := by simp [le]

theorem decode_ext_le (n : Nat) (word : Word) :
    decLE (Ext.leBytes word n) = word.toNat % 2 ^ (8 * n) := by
  rw [mt_decLE_eq, Ext.leValue_leBytes]

theorem unpack_le (n : Nat) (word : Word) :
    unpack (le n word) = ((word.setWidth (8 * n)).setWidth 64) := by
  apply BitVec.eq_of_toNat_eq
  simp [unpack, decode_le, BitVec.toNat_setWidth]

theorem low_sign_extend (v : BitVec 32) : (v.signExtend 64).setWidth 32 = v := by
  ext i within
  simp [BitVec.getElem_signExtend, within, show i < 64 by omega]

theorem virtual_encoding (k : Int32) : virtualEncoding k = expectedSqlite k := by
  simp [virtualEncoding, operand, unpack_le, expectedSqlite, expectedQuery, Observation.expected,
    Observation.sqlite, Int32.toInt64, Int64.toBitVec, low_sign_extend]

theorem x86Word_eq_unpack (bytes : List Silmaril.Process.Byte) : x86Word bytes = unpack bytes := by
  simp [x86Word, unpack, mt_decLE_eq]

theorem binary_encoding (k : Int32) : binaryEncoding k = expectedQuery k := by
  simp [binaryEncoding, operand, x86Word_eq_unpack, copyDword,
    ← mt_le_eq, take_mt_le, unpack_le, low_sign_extend,
    expectedQuery, Observation.expected, Int32.toInt64, Int64.toBitVec]

set_option maxHeartbeats 1500000
set_option maxRecDepth 30000
set_option cbv.maxSteps 3000000

attribute [local cbv_opaque] Memory.install Std.ExtHashMap.emptyWithCapacity install
attribute [local cbv_opaque] Nat.div Nat.mod Nat.shiftRight Nat.add Nat.mul Nat.sub
attribute [local cbv_opaque] le Ext.leBytes Ext.leValue decLE BitVec.signExtend
attribute [local cbv_eval] get_install read_install get_spans get_empty
attribute [local cbv_eval] length_mt_le Ext.length_leBytes take_mt_le take_leBytes decode_le
attribute [local cbv_eval] Ext.leValue_leBytes decode_ext_le BitVec.toNat_signExtend
attribute [local cbv_eval] Ext.leValue.eq_1 Ext.leValue.eq_2 decLE.eq_1 decLE.eq_2

theorem virtual_values (mode : Bool) (k : Int32) :
    observeVirtual (initial mode k).ms = some (expectedSqlite k) := by
  rw [← virtual_encoding]
  cases mode <;> cbv

end Silmaril.Proofs.Elf.Corpus.SqliteSelectConst
