module

public import Silmaril.Elf.Corpus.SqliteSelectConst.Execution.Defs
import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Evaluation
import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Values

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteSelectConst

open Silmaril.Elf.Corpus.SqliteSelectConst
open Silmaril.Process (Memory)
open Silmaril.Process.Mt (le decLE)
open Silmaril.X86

private theorem xor_result {n : Nat} (x : BitVec n) : Ext.AluOp.resultN .xor x x = 0 := by
  simp [Ext.AluOp.resultN]

private theorem xor_flags {n : Nat} (x : BitVec n) :
    Ext.AluOp.flagsN .xor x x = Ext.logicFlagsN (0#n) := by
  simp [Ext.AluOp.flagsN]

private theorem ext_decode_mt (n : Nat) (word : Word) :
    Ext.leValue (le n word) = word.toNat % 2 ^ (8 * n) := by
  rw [mt_le_eq, Ext.leValue_leBytes]

private theorem drop_leBytes (word : Word) (n offset : Nat) :
    (Ext.leBytes word n).drop offset = Ext.leBytes (word >>> (8 * offset)) (n - offset) := by
  apply List.ext_getElem
  · simp
  · intro index left right
    simp only [List.getElem_drop, Ext.leBytes, List.getElem_ofFn, Machine.LittleEndian.wordByte]
    rw [← BitVec.shiftRight_add]
    congr 2
    omega

private theorem drop_mt_le (n offset : Nat) (word : Word) :
    (le n word).drop offset = le (n - offset) (word >>> (8 * offset)) := by
  simp only [mt_le_eq, drop_leBytes]

set_option maxHeartbeats 30000000
set_option maxRecDepth 120000
set_option cbv.maxSteps 24000000

attribute [local cbv_opaque] Memory.install Std.ExtHashMap.emptyWithCapacity install
attribute [local cbv_opaque] Nat.div Nat.mod Nat.shiftRight
attribute [local cbv_opaque] le Ext.leBytes Ext.leValue decLE
attribute [local cbv_eval] get_install read_install get_spans get_empty
attribute [local cbv_eval] length_mt_le Ext.length_leBytes take_mt_le take_leBytes decode_le
attribute [local cbv_eval] drop_mt_le drop_leBytes
attribute [local cbv_eval] Ext.leValue_leBytes decode_ext_le ext_decode_mt
attribute [local cbv_eval] Ext.leValue.eq_1 Ext.leValue.eq_2 decLE.eq_1 decLE.eq_2
attribute [local cbv_eval] xor_result xor_flags BitVec.xor_self Nat.xor_self

private theorem observed_null (k : Int32) : observeQuery false k = some (expectedQuery k) := by
  rw [← binary_encoding]
  cbv

private theorem observed_full (k : Int32) : observeQuery true k = some (expectedQuery k) := by
  rw [← binary_encoding]
  cbv

theorem observed_values (mode : Bool) (k : Int32) :
    observeQuery mode k = some (expectedQuery k) := by
  cases mode
  · exact observed_null k
  · exact observed_full k

end Silmaril.Proofs.Elf.Corpus.SqliteSelectConst
