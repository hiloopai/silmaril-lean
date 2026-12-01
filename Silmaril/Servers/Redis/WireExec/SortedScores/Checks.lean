module

public import Silmaril.Servers.Redis.WireExec.SortedScores.Defs
import Silmaril.Servers.Redis.WireExec.SortedScores.Thms
import Silmaril.Servers.Redis.WireHistory.SortedScores.Thms
import Silmaril.Servers.Redis.Data.AdmissibleHistory.Thms
import all Silmaril.Servers.Redis.Data.SortedSets.Defs
import all Silmaril.Servers.Redis.Data.Sets.Defs
import all Init.Data.Int.Repr
import all Init.Data.Repr

namespace Silmaril.Servers.Redis.WireExec.SortedScores

open Data.AdmissibleHistory (Completed serialLog)
open Data.SortedSets (Entry Score SortedSet)
open Data.TypedExec (batchLog)
open ListArgv (ascii)
open WireHistory (Slot)
open WireHistory.SortedScores (ofSortedSet response)

set_option maxRecDepth 6000

private def key : Key := [0, 255]
private def missing := ascii "missing"
private def text := ascii "text"
private def pool := ascii "pool"
private def a := ascii "a"
private def b := ascii "b"
private def zero : Score := ⟨0, by decide, by decide⟩
private def inf : Score := ⟨0x7ff0000000000000, by decide, by decide⟩
private def zeroEntry : Entry := ⟨[], zero⟩
private def infEntry : Entry := ⟨[255], inf⟩
private def seeded : SortedSet := ⟨[zeroEntry, infEntry], by decide, by decide⟩
private def trimmed : SortedSet := ⟨[infEntry], by decide, by decide⟩

private def initial : Data.Store :=
  let base := (Data.Store.empty.setString text (ascii "abc")).write key (some (.sortedSet seeded))
  base.write pool (some (.memberSet ⟨[a, b], by decide, by decide⟩))

private def removed : Data.Store := initial.write key (some (.sortedSet trimmed))
private def sampled (chooseB : Bool) : Bytes := if chooseB then b else a
private def final (chooseB : Bool) : Data.Store :=
  removed.write pool (some (.memberSet ⟨[sampled (!chooseB)], by simp, by simp⟩))

private def config : Data.Lcs.Config := ⟨⟨1048576⟩, by unfold Data.Limits.Valid; decide⟩
private def sparseMaxBytes := 3000

private def line (value : String) : Bytes := ascii (value ++ "\r\n")
private def frame (argv : List Bytes) : Bytes :=
  line s!"*{argv.length}" ++ argv.flatMap (fun arg => line s!"${arg.length}" ++ arg ++ line "")

private abbrev setRequest (command : Data.Sets.Command) : Request :=
  .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (WireHistory.ofSet command)))))))))

private structure Operation where
  slot : Slot
  bytes : Bytes
  request : Request
  reply : Response

private def popReply (chooseB : Bool) : Data.Response := .ok (.array [.bulk (sampled chooseB)])

private def operations (chooseB : Bool) : List Operation :=
  [⟨⟨71, 2, 3⟩, line "zScOrE \"\\x00\\xff\" \"\"", ofSortedSet (.zscore key []), .ok (.score zero)⟩,
   ⟨⟨13, 4, 5⟩, frame [ascii "zMsCoRe", key, [255], missing, [], [255], missing],
     ofSortedSet (.zmscore key [255] [missing, [], [255], missing]),
     .ok (.array [.score inf, .null, .score zero, .score inf, .null])⟩,
   ⟨⟨42, 6, 7⟩, frame [ascii "ZREM", key, []],
     ofSortedSet (.zrem key [] []), .ok (.integer 1)⟩,
   ⟨⟨19, 8, 9⟩, frame [ascii "ZSCORE", key, []], ofSortedSet (.zscore key []), .ok .null⟩,
   ⟨⟨56, 10, 11⟩, line "ZSCORE text member",
     ofSortedSet (.zscore text (ascii "member")), response (.error .wrongType)⟩,
   ⟨⟨38, 12, 13⟩, frame [ascii "ZMSCORE", text, [], missing],
     ofSortedSet (.zmscore text [] [missing]), response (.error .wrongType)⟩,
   ⟨⟨97, 14, 15⟩, line "lcs text text LEN", .inr (.len text text), .ok (.integer 3)⟩,
   ⟨⟨61, 16, 17⟩, line "SPOP pool 1", setRequest (.spop pool (some 1)), response (popReply chooseB)⟩]

private def slots := (operations false).map Operation.slot
private def bytes := (operations false).flatMap Operation.bytes
private def calls := (operations false).map fun op => invoke 0 op.slot op.request
private def replies (chooseB : Bool) := (operations chooseB).map Operation.reply
private def replyAt (chooseB : Bool) (id : Nat) : Response :=
  (((operations chooseB).find? fun op => op.slot.id == id).map Operation.reply).getD (.ok .null)
private def plain : WireHistory.ClientLog := ⟨0, bytes, slots⟩

private def multi : Slot := ⟨6, 0, 1⟩
private def exec : Slot := ⟨8, 18, 19⟩
private def multiBytes := line "mUlTi"
private def execBytes := frame [ascii "eXeC"]
private def batch : Batch Request := ⟨multi, calls, exec⟩
private def tx : ClientLog := ⟨0, multiBytes ++ bytes ++ execBytes, .transaction [] multi slots exec []⟩
private def txReply (chooseB : Bool) (id : Nat) : FrameReply :=
  if id = multi.id then .multiOK else if id = exec.id then .exec (replies chooseB) else .queued
private def txHistory (chooseB : Bool) : Completed Action ActionReply :=
  ⟨[batch.call 0], FrameReply.actionReply ∘ txReply chooseB⟩

private abbrev handler := WireHistory.SortedScores.atomic config sparseMaxBytes

private theorem fifoLegal (chooseB : Bool) :
    State.Legal handler initial (batchLog batch.fifo (replies chooseB)) (final chooseB) := by
  refine ⟨initial, ?_, initial, ?_, removed, ?_, removed, ?_, removed, ?_, removed, ?_, removed, rfl,
    final chooseB, ?_, rfl⟩
  · exact ⟨_, ⟨_, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩
  · exact ⟨_, ⟨_, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩
  · exact ⟨_, ⟨_, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩
  · exact ⟨_, ⟨_, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩
  · exact ⟨_, ⟨_, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩
  · exact ⟨_, ⟨_, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩
  · refine ⟨_, ⟨_, ⟨popReply chooseB, ⟨[sampled chooseB], ?_⟩, rfl⟩, rfl⟩, ?_⟩
    all_goals cases chooseB <;> rfl

/-- Both inherited SPOP choices replay with their corresponding full store,
including a sorted-set deletion between the two score reads. -/
theorem mixedUnbatchedReplay (chooseB : Bool) :
    WireHistory.SortedScores.wireReplay config sparseMaxBytes initial [plain] (replyAt chooseB)
      (List.replicate slots.length 0) (serialLog (replyAt chooseB) calls, final chooseB) := by
  have completed : WireHistory.SortedScores.complete config [plain] (replyAt chooseB) =
      some ⟨calls, replyAt chooseB⟩ := by cbv
  apply (WireHistory.SortedScores.wireReplay_iff _ _ _ _ _ _ _ completed).mpr
  have sameOps : State.opsHistory (serialLog (replyAt chooseB) calls) =
      State.opsHistory (batchLog batch.fifo (replies chooseB)) := by cases chooseB <;> rfl
  refine ⟨calls, rfl, rfl, ?_⟩
  rw [sameOps]
  obtain ⟨_, first, _, second, _, third, _, fourth, _, fifth, _, sixth, _, seventh, _, eighth, rfl⟩ := fifoLegal chooseB
  exact .cons first <| .cons second <| .cons third <| .cons fourth <|
    .cons fifth <| .cons sixth <| .cons seventh <| .cons eighth <| .nil _

theorem mixedExecReplay (chooseB : Bool) :
    wireReplay config sparseMaxBytes initial [tx] (txReply chooseB) [0]
      (serialLog (txHistory chooseB).reply (txHistory chooseB).calls, final chooseB) := by
  have completed : complete config [tx] (txReply chooseB) = some (txHistory chooseB) := by cases chooseB <;> cbv
  apply (wireReplay_iff _ _ _ _ _ _ _ completed).mpr
  exact ⟨(txHistory chooseB).calls, rfl, rfl, .cons ⟨rfl, fifoLegal chooseB⟩ (.nil _)⟩

theorem mixedExecOccurrences (chooseB : Bool) :
    batch.queued.map (fun call => (⟨call.id, call.invoked, call.returned⟩ : Slot)) = slots ∧
      (batch.occurrences (replies chooseB)).map Prod.fst = slots.map Slot.id ∧
      ((batch.occurrences (replies chooseB)).map Prod.snd).map State.Op.resp = replies chooseB := by
  have source := (decodeClient_iff config tx ⟨[], some batch, []⟩).mp (by cbv)
  obtain ⟨_, _, _, _, _, _, ids, _, observed, _, _⟩ :=
    replay_exec (log := tx) (batch := batch) (front := []) (back := []) (replies := replies chooseB)
      (List.mem_cons_self ..) rfl source (mixedExecReplay chooseB)
  exact ⟨queued_slots source, ids, observed⟩

private theorem appendFrame {bytes : Bytes} {result : Except WireHistory.SortedScores.Error Request}
    (read : WireHistory.SortedScores.decodeFrame config bytes = .ok (result, [])) (suffix : Bytes) :
    WireHistory.SortedScores.decodeFrame config (bytes ++ suffix) = .ok (result, suffix) := by
  obtain ⟨wire, argv, frame, same, decoded⟩ := (WireHistory.SortedScores.decodeFrame_iff ..).mp read
  rw [List.append_nil] at same
  exact (WireHistory.SortedScores.decodeFrame_iff ..).mpr ⟨wire, argv, frame, congrArg (· ++ suffix) same, decoded⟩

theorem frameBoundaries (suffix : Bytes) :
    WireHistory.SortedScores.decodeFrame config (line "ZSCORE key" ++ suffix) =
      .ok (.error (.inr (.wrongArity .zscore)), suffix) ∧
    WireHistory.SortedScores.decodeFrame config (frame [ascii "ZMSCORE", [], []] ++ suffix) =
      .ok (.ok (ofSortedSet (.zmscore [] [] [])), suffix) ∧
    SortedSetArgv.Scores.decode [ascii "ZSCORE" ++ [0], [], []] = none ∧
    (WireHistory.SortedScores.decode [ascii "ZCOUNT", [], ascii "-inf", ascii "+inf"]).toOption = none ∧
    (WireHistory.SortedScores.decode [ascii "ZADD", [], ascii "0", []]).toOption = none := by
  exact ⟨appendFrame (by cbv) suffix, appendFrame (by cbv) suffix, rfl, rfl, rfl⟩

public def probeControls : Bytes × Bytes := (multiBytes, execBytes)
public def probeOperations (chooseB : Bool) : List (Bytes × Response) :=
  (operations chooseB).map fun op => (op.bytes, op.reply)
public def probeStores (chooseB : Bool) : List (List (Key × Option Data.Value)) :=
  [initial, initial, initial, removed, removed, removed, removed, removed, final chooseB].map fun store =>
    [key, text, pool, missing].map fun name => (name, store name)

end Silmaril.Servers.Redis.WireExec.SortedScores
