module

public import Silmaril.Elf.Corpus.SqliteSelectConst.Frame.Defs
public import Silmaril.Elf.Corpus.SqliteSelectConst.Execution.Thms
import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Evaluation

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteSelectConst

open Silmaril.Elf.Corpus.SqliteSelectConst
open Silmaril.Process (Memory ByteMemory)
open Silmaril.X86

private def retained (call : Call) (bytes : ByteMemory) : ByteMemory :=
  bytes.filter fun address _ => call.outside address

private theorem checkedFrameInstall (call : Call) (bytes : ByteMemory) (base : Nat) (payload : List Silmaril.Process.Byte) :
    (Memory.install bytes base payload).filter (fun address _ => call.outside address) =
      if ((List.range payload.length).all fun i => !call.outside (base + i)) then
        bytes.filter (fun address _ => call.outside address)
      else retained call (Memory.install bytes base payload) :=
  frame_install call bytes base payload

private theorem xor_result {n : Nat} (x : BitVec n) : Ext.AluOp.resultN .xor x x = 0 := by
  simp [Ext.AluOp.resultN]

private theorem xor_flags {n : Nat} (x : BitVec n) :
    Ext.AluOp.flagsN .xor x x = Ext.logicFlagsN (0#n) := by
  simp [Ext.AluOp.flagsN]

set_option maxHeartbeats 30000000
set_option maxRecDepth 120000
set_option cbv.maxSteps 24000000

attribute [local cbv_opaque] Memory.install Std.ExtHashMap.emptyWithCapacity install
attribute [local cbv_opaque] Nat.div Nat.mod Nat.shiftRight Std.ExtHashMap.filter retained
attribute [local cbv_eval] get_install get_spans get_empty read_install checkedFrameInstall
attribute [local cbv_eval] xor_result xor_flags BitVec.xor_self Nat.xor_self

private theorem frame_null (k : Int32) : frameCheck false k := by cbv
private theorem frame_full (k : Int32) : frameCheck true k := by cbv

theorem checked_frames (mode : Bool) (k : Int32) : frameCheck mode k := by
  cases mode
  · exact frame_null k
  · exact frame_full k

theorem query_frames {mode : Bool} {k : Int32}
    {row column done : Silmaril.Process.Mt.X86.XCfg Unit}
    (execution : runQuery mode k = some (row, column, done)) :
    (initial mode k).ms.WritesWithin row.ms (fun a => Call.stepRow.outside a = false) ∧
      row.ms.WritesWithin column.ms (fun a => Call.columnInt0.outside a = false) ∧
      column.ms.WritesWithin done.ms (fun a => Call.stepDone.outside a = false) ∧
      valueAt row 0x201034 4 = valueAt column 0x201034 4 := by
  have frame := checked_frames mode k
  unfold frameCheck at frame
  rw [execution] at frame
  obtain ⟨rowBytes, colBytes, doneBytes, rowMap, colMap, doneMap, rc, _⟩ := frame
  exact ⟨frame_of_bytes rowMap rowBytes, frame_of_bytes colMap colBytes,
    frame_of_bytes doneMap doneBytes, rc⟩

theorem query_fixed_stores {mode : Bool} {k : Int32}
    {row column done : Silmaril.Process.Mt.X86.XCfg Unit}
    (execution : runQuery mode k = some (row, column, done)) :
    (∀ span ∈ Call.stepRow.fixedStores, row.ms.readBytes span.address span.width = some span.bytes) ∧
    (∀ span ∈ Call.columnInt0.fixedStores, column.ms.readBytes span.address span.width = some span.bytes) ∧
    (∀ span ∈ Call.stepDone.fixedStores, done.ms.readBytes span.address span.width = some span.bytes) := by
  have frame := checked_frames mode k
  unfold frameCheck at frame
  rw [execution] at frame
  obtain ⟨_, _, _, _, _, _, _, rowStores, colStores, doneStores⟩ := frame
  exact ⟨fun s h => beq_iff_eq.mp (List.all_eq_true.mp rowStores s h),
    fun s h => beq_iff_eq.mp (List.all_eq_true.mp colStores s h),
    fun s h => beq_iff_eq.mp (List.all_eq_true.mp doneStores s h)⟩

end Silmaril.Proofs.Elf.Corpus.SqliteSelectConst
