module

import Silmaril.Servers.Redis.WireExec.Lcs.Thms
import Silmaril.Servers.Redis.WireHistory.Lcs.Thms
import Silmaril.Servers.Redis.Data.HyperLogLog.Thms
import all Silmaril.Servers.Redis.Data.HyperLogLog.Defs
import all Silmaril.Servers.Redis.Data.Strings.Defs

namespace Silmaril.Servers.Redis.WireExec.Lcs

open Data.AdmissibleHistory (Completed serialLog)
open WireHistory (Slot)
open ListArgv (ascii)

set_option maxRecDepth 6000

private def left := ascii "left"
private def right := ascii "right"
private def hll : Key := [0, 255]
private def cells := ascii "cells"
private def initial := (Data.Store.empty.setString left (ascii "abXcde")).setString right (ascii "zabYcde")
private def arraySet : Data.Arrays.Command := .arset cells 2 (ascii "x") []
private def withArray := initial.write cells (some (.array ⟨[(2, ascii "x")]⟩))
private def hllBytes : Bytes := [72, 89, 76, 76, 1] ++ List.replicate 10 0 ++ [128, 87, 49, 132, 104, 204]
private def final := withArray.setString hll hllBytes

private def config : Data.Lcs.Config := ⟨⟨1048576⟩, by unfold Data.Limits.Valid; decide⟩
private def sparseMaxBytes := 21

private structure Operation where
  slot : Slot
  bytes : Bytes
  request : Request
  reply : Response

private def operations : List Operation :=
  [⟨⟨71, 2, 3⟩, ascii "ARSET cells 2 x\r\n", .inl (.inl (.inl (.inr arraySet))), .ok (.integer 1)⟩,
   ⟨⟨13, 4, 5⟩, ascii "*6\r\n$3\r\nLCS\r\n$5\r\ncells\r\n$5\r\nright\r\n$3\r\nIDX\r\n$11\r\nMINMATCHLEN\r\n$2\r\n+1\r\n",
     .inr (.idx cells right (some (2^63)) false), .error (.inr .nonStringKey)⟩,
   ⟨⟨42, 6, 7⟩, ascii "lcs left right IDX MINMATCHLEN +1\r\n",
     .inr (.idx left right (some (2^63)) false), .error (.inr .invalidMinMatchLen)⟩,
   ⟨⟨19, 8, 9⟩, ascii "pFaDd \"\\x00\\xff\" \"\"\r\n", .inl (.inr (.pfadd hll [[]])), .ok (.integer 1)⟩,
   ⟨⟨56, 10, 11⟩, ascii "*3\r\n$5\r\nPFADD\r\n$2\r\n" ++ hll ++ ascii "\r\n$0\r\n\r\n",
     .inl (.inr (.pfadd hll [[]])), .ok (.integer 0)⟩,
   ⟨⟨38, 12, 13⟩, ascii "LCS left right WITHMATCHLEN MINMATCHLEN 3 iDx\r\n",
     .inr (.idx left right (some 3) true),
     .ok (.array [.bulk (ascii "matches"),
       .array [.array [.array [.integer 3, .integer 5], .array [.integer 4, .integer 6], .integer 3]],
       .bulk (ascii "len"), .integer 5])⟩,
   ⟨⟨97, 14, 15⟩, ascii "lcs \"\\x00\\xff\" \"\\x00\\xff\" LEN\r\n",
     .inr (.len hll hll), .ok (.integer 21)⟩]

private def slots := operations.map Operation.slot
private def bytes := operations.flatMap Operation.bytes
private def calls := operations.map fun op => invoke 0 op.slot op.request
private def replies := operations.map Operation.reply
private def replyAt (id : Nat) : Response :=
  ((operations.find? fun op => op.slot.id == id).map Operation.reply).getD (.ok .null)
private def plain : WireHistory.ClientLog := ⟨0, bytes, slots⟩

private def multiSlot : Slot := ⟨6, 0, 1⟩
private def execSlot : Slot := ⟨8, 16, 17⟩
private def batch : Batch Request := ⟨multiSlot, calls, execSlot⟩
private def tx : ClientLog := ⟨0, ascii "MULTI\r\n" ++ bytes ++ ascii "*1\r\n$4\r\neXeC\r\n",
  .transaction [] multiSlot slots execSlot []⟩
private def txReply (id : Nat) : FrameReply :=
  if id = multiSlot.id then .multiOK else if id = execSlot.id then .exec replies else .queued
private def txHistory : Completed Action ActionReply :=
  ⟨[batch.call 0], FrameReply.actionReply ∘ txReply⟩

private abbrev handler := WireHistory.Lcs.atomic config sparseMaxBytes

private theorem fifoLegal : State.Legal handler initial (Data.TypedExec.batchLog batch.fifo replies) final :=
  ⟨withArray, ⟨.ok (.integer 1), ⟨.ok (.integer 1), ⟨.ok (.integer 1), rfl, rfl⟩, rfl⟩, rfl⟩,
    withArray, rfl, withArray, rfl, final, ⟨.ok (.integer 1), ⟨.ok (.integer 1), rfl, rfl⟩, rfl⟩,
    final, ⟨.ok (.integer 0), ⟨.ok (.integer 0), rfl, rfl⟩, rfl⟩, final, rfl, final, rfl, rfl⟩

/-- Mixed inline and RESP2 frames preserve the entire ending store and their
original metadata. The repeated PFADD has two different frame IDs and replies. -/
theorem mixedUnbatchedReplay :
    WireHistory.Lcs.wireReplay config sparseMaxBytes initial [plain] replyAt [0, 0, 0, 0, 0, 0, 0]
      (serialLog replyAt calls, final) := by
  have completed : WireHistory.Lcs.complete config [plain] replyAt = some ⟨calls, replyAt⟩ := by cbv
  apply (WireHistory.Lcs.wireReplay_iff _ _ _ _ _ _ _ completed).mpr
  have sameOps : State.opsHistory (serialLog replyAt calls) =
      State.opsHistory (Data.TypedExec.batchLog batch.fifo replies) := by cbv
  refine ⟨calls, rfl, rfl, ?_⟩
  rw [sameOps]
  obtain ⟨_, first, _, second, _, third, _, fourth, _, fifth, _, sixth, _, seventh, rfl⟩ := fifoLegal
  exact .cons first (.cons second (.cons third (.cons fourth (.cons fifth (.cons sixth (.cons seventh (.nil _)))))))

theorem mixedExecReplay :
    wireReplay config sparseMaxBytes initial [tx] txReply [0]
      (serialLog txHistory.reply txHistory.calls, final) := by
  have completed : complete config [tx] txReply = some txHistory := by cbv
  apply (wireReplay_iff _ _ _ _ _ _ _ completed).mpr
  exact ⟨txHistory.calls, rfl, rfl, .cons ⟨rfl, fifoLegal⟩ (.nil _)⟩

theorem mixedExecOccurrences :
    (batch.occurrences replies).map Prod.fst = slots.map Slot.id ∧
      ((batch.occurrences replies).map Prod.snd).map State.Op.resp = replies := by
  have source := (decodeClient_iff config tx ⟨[], some batch, []⟩).mp (by cbv)
  obtain ⟨_, _, _, _, _, _, ids, _, observed, _, _⟩ :=
    replay_exec (log := tx) (batch := batch) (front := []) (back := []) (replies := replies)
      (List.mem_cons_self ..) rfl source mixedExecReplay
  exact ⟨ids, observed⟩

private def upper : Data.Lcs.Config := ⟨⟨4 * 2 ^ 32⟩, by unfold Data.Limits.Valid; decide⟩

theorem bulkAndWorkspaceBoundaries :
    Wire.readFrameAt config.val.maxBulkLen (ascii "*1\r\n$1048576\r\n") = .error .incomplete ∧
    Wire.readFrameAt config.val.maxBulkLen (ascii "*1\r\n$1048577\r\n") = .error .invalid ∧
    Wire.readFrameAt upper.val.maxBulkLen (ascii "*1\r\n$17179869184\r\n") = .error .incomplete ∧
    Wire.readFrameAt upper.val.maxBulkLen (ascii "*1\r\n$17179869185\r\n") = .error .invalid ∧
    Data.Lcs.checkWorkspace config 0 262143 = .ok () ∧
    Data.Lcs.checkWorkspace config 0 262144 = .error .workspaceExceedsLimit ∧
    Data.Lcs.checkWorkspace upper 65535 65535 = .ok () ∧
    Data.Lcs.checkWorkspace upper 65535 65536 = .error .workspaceExceedsLimit :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Silmaril.Servers.Redis.WireExec.Lcs
