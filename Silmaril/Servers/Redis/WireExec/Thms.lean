module

public import Silmaril.Servers.Redis.WireExec.Defs
public import Silmaril.Servers.Redis.Data.TypedExec.Thms
public import Silmaril.Servers.Redis.Transaction.Defs
public import Batteries.Data.List.Basic
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Proofs.Servers.Redis.WireExec.Bridge

public section

namespace Silmaril.Servers.Redis.WireExec

open WireHistory (Request Slot)
open Data (Limits Response)
open Data.AdmissibleHistory (Completed Outcome)
open Data.TypedExec (Action ActionReply)

theorem control_readAt_iff {maxBulkLen : Nat} (control : Control) (bytes rest : Bytes) :
    control.readAt maxBulkLen bytes = some rest ↔ control.PrefixAt maxBulkLen bytes rest :=
  Proofs.Servers.Redis.WireExec.control_readAt_iff control bytes rest

theorem control_read_iff (control : Control) (bytes rest : Bytes) :
    control.read bytes = some rest ↔ control.Prefix bytes rest :=
  control_readAt_iff (maxBulkLen := Resp.maxBulkLength) control bytes rest

theorem decodePrefixWithAt_iff {maxBulkLen : Nat} {Req Err : Type}
    {decodeArgv : List Bytes → Except Err Req}
    {frames : Nat → Bytes → List Slot → History Req → Prop}
    (exactLog : ∀ client bytes slots calls,
      WireHistory.decodeLogWithAt maxBulkLen decodeArgv client bytes slots = some calls ↔
        frames client bytes slots calls)
    (client : Nat) (bytes : Bytes) (slots : List Slot)
    (calls : History Req) (rest : Bytes) :
    decodePrefixWithAt maxBulkLen decodeArgv client bytes slots = some (calls, rest) ↔
      CommandPrefixWith frames client bytes slots calls rest :=
  Proofs.Servers.Redis.WireExec.decodePrefixWithAt_iff exactLog client bytes slots calls rest

theorem decodePrefixWith_iff {Req Err : Type}
    {decodeArgv : List Bytes → Except Err Req}
    {frames : Nat → Bytes → List Slot → History Req → Prop}
    (exactLog : ∀ client bytes slots calls,
      WireHistory.decodeLogWith decodeArgv client bytes slots = some calls ↔
        frames client bytes slots calls)
    (client : Nat) (bytes : Bytes) (slots : List Slot)
    (calls : History Req) (rest : Bytes) :
    decodePrefixWith decodeArgv client bytes slots = some (calls, rest) ↔
      CommandPrefixWith frames client bytes slots calls rest :=
  decodePrefixWithAt_iff (maxBulkLen := Resp.maxBulkLength) exactLog client bytes slots calls rest

theorem decodeClientWithAt_iff {maxBulkLen : Nat} {Req Err : Type}
    {decodeArgv : List Bytes → Except Err Req}
    {frames : Nat → Bytes → List Slot → History Req → Prop}
    (exactLog : ∀ client bytes slots calls,
      WireHistory.decodeLogWithAt maxBulkLen decodeArgv client bytes slots = some calls ↔
        frames client bytes slots calls)
    (log : ClientLog) (decoded : Decoded Req) :
    decodeClientWithAt maxBulkLen decodeArgv log = some decoded ↔
      DecodesWithAt maxBulkLen frames log.client log.bytes log.layout decoded :=
  Proofs.Servers.Redis.WireExec.decodeClientWithAt_iff exactLog log decoded

theorem decodeClientWith_iff {Req Err : Type}
    {decodeArgv : List Bytes → Except Err Req}
    {frames : Nat → Bytes → List Slot → History Req → Prop}
    (exactLog : ∀ client bytes slots calls,
      WireHistory.decodeLogWith decodeArgv client bytes slots = some calls ↔
        frames client bytes slots calls)
    (log : ClientLog) (decoded : Decoded Req) :
    decodeClientWith decodeArgv log = some decoded ↔
      DecodesWith frames log.client log.bytes log.layout decoded :=
  decodeClientWithAt_iff (maxBulkLen := Resp.maxBulkLength) exactLog log decoded

theorem prefix_slotsWithAt {maxBulkLen : Nat} {Req Err : Type}
    {decodeArgv : List Bytes → Except Err Req}
    {frames : Nat → Bytes → List Slot → History Req → Prop}
    (exactLog : ∀ client bytes slots calls,
      WireHistory.decodeLogWithAt maxBulkLen decodeArgv client bytes slots = some calls ↔
        frames client bytes slots calls)
    {client : Nat} {bytes rest : Bytes} {slots : List Slot}
    {calls : History Req} (h : CommandPrefixWith frames client bytes slots calls rest) :
    calls.map (fun call => (⟨call.id, call.invoked, call.returned⟩ : Slot)) = slots :=
  Proofs.Servers.Redis.WireExec.prefix_slotsWithAt exactLog h

theorem prefix_slotsWith {Req Err : Type}
    {decodeArgv : List Bytes → Except Err Req}
    {frames : Nat → Bytes → List Slot → History Req → Prop}
    (exactLog : ∀ client bytes slots calls,
      WireHistory.decodeLogWith decodeArgv client bytes slots = some calls ↔
        frames client bytes slots calls)
    {client : Nat} {bytes rest : Bytes} {slots : List Slot}
    {calls : History Req} (h : CommandPrefixWith frames client bytes slots calls rest) :
    calls.map (fun call => (⟨call.id, call.invoked, call.returned⟩ : Slot)) = slots :=
  prefix_slotsWithAt (maxBulkLen := Resp.maxBulkLength) exactLog h

theorem completeWithAt_iff {maxBulkLen : Nat} {Req Err HandlerError : Type}
    {decodeArgv : List Bytes → Except Err Req}
    {frames : Nat → Bytes → List Slot → History Req → Prop}
    (exactLog : ∀ client bytes slots calls,
      WireHistory.decodeLogWithAt maxBulkLen decodeArgv client bytes slots = some calls ↔
        frames client bytes slots calls)
    (clients : List ClientLog) (reply : Nat → FrameReply HandlerError)
    (history : Completed (Action Req) (ActionReply (Except HandlerError Data.Reply))) :
    completeWithAt maxBulkLen decodeArgv clients reply = some history ↔
      Clean clients reply ∧ ∃ calls,
        List.Forall₂ (fun log actions => ∃ decoded,
          DecodesWithAt maxBulkLen frames log.client log.bytes log.layout decoded ∧ actions = decoded.calls log.client)
          clients calls ∧ history = ⟨calls.flatten, FrameReply.actionReply ∘ reply⟩ :=
  Proofs.Servers.Redis.WireExec.completeWithAt_iff exactLog clients reply history

theorem completeWith_iff {Req Err HandlerError : Type}
    {decodeArgv : List Bytes → Except Err Req}
    {frames : Nat → Bytes → List Slot → History Req → Prop}
    (exactLog : ∀ client bytes slots calls,
      WireHistory.decodeLogWith decodeArgv client bytes slots = some calls ↔
        frames client bytes slots calls)
    (clients : List ClientLog) (reply : Nat → FrameReply HandlerError)
    (history : Completed (Action Req) (ActionReply (Except HandlerError Data.Reply))) :
    completeWith decodeArgv clients reply = some history ↔
      Clean clients reply ∧ ∃ calls,
        List.Forall₂ (fun log actions => ∃ decoded,
          DecodesWith frames log.client log.bytes log.layout decoded ∧ actions = decoded.calls log.client)
          clients calls ∧ history = ⟨calls.flatten, FrameReply.actionReply ∘ reply⟩ :=
  completeWithAt_iff (maxBulkLen := Resp.maxBulkLength) exactLog clients reply history

theorem decodePrefix_iff (client : Nat) (bytes : Bytes) (slots : List Slot)
    (calls : History Request) (rest : Bytes) :
    decodePrefix client bytes slots = some (calls, rest) ↔
      CommandPrefix client bytes slots calls rest :=
  decodePrefixWith_iff WireHistory.decodeLog_iff client bytes slots calls rest

theorem decodeClient_iff (log : ClientLog) (decoded : Decoded) :
    decodeClient log = some decoded ↔ Decodes log.client log.bytes log.layout decoded :=
  decodeClientWith_iff WireHistory.decodeLog_iff log decoded

/-- Admitted frames keep their occurrence IDs and both event positions in byte order. -/
theorem prefix_slots {client : Nat} {bytes rest : Bytes} {slots : List Slot}
    {calls : History Request} (h : CommandPrefix client bytes slots calls rest) :
    calls.map (fun call => (⟨call.id, call.invoked, call.returned⟩ : Slot)) = slots :=
  prefix_slotsWith WireHistory.decodeLog_iff h

/-- The finite clean-log premises give the exact outer history and its recorded replies. -/
theorem complete_iff (clients : List ClientLog) (reply : Nat → FrameReply)
    (history : Completed Action ActionReply) :
    complete clients reply = some history ↔
      Clean clients reply ∧ ∃ calls,
        List.Forall₂ (fun log actions => ∃ decoded,
          Decodes log.client log.bytes log.layout decoded ∧ actions = decoded.calls log.client)
          clients calls ∧ history = ⟨calls.flatten, FrameReply.actionReply ∘ reply⟩ :=
  completeWith_iff WireHistory.decodeLog_iff clients reply history

/-- The FIFO from the framed batch is the one sent to the runner at #5936's
clean EXEC preflight boundary. Dispatch uses the store supplied at EXEC. -/
theorem clean_preflight {σ Reply Rejection : Type} (batch : Batch) (store : σ)
    (runOne : σ → Request → Reply × σ)
    (runBatch : σ → List Request → List Reply × σ) (aborts : Rejection → Bool) :
    Transaction.Dispatch.stepWith runOne runBatch aborts store
      (.multi batch.fifo.reverse false) .exec =
      (.exec (runBatch store batch.fifo).1, .idle, (runBatch store batch.fifo).2) := by
  simp [Transaction.Dispatch.stepWith]

theorem observedAtomic_eq (limits : Limits) : observedAtomic limits = Data.TypedExec.atomic limits :=
  Proofs.Servers.Redis.WireExec.observedAtomic_eq limits

/-- Each choice list yields exactly the identified typed outer log and full final
store allowed by the typed EXEC replay. -/
theorem wireReplay_iff (limits : Limits) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → FrameReply) (choices : List Nat) (outcome : Outcome Action ActionReply)
    {history : Completed Action ActionReply} (clean : complete clients reply = some history) :
    wireReplay limits initial clients reply choices outcome ↔
      Data.AdmissibleHistory.replay (Data.TypedExec.atomic limits) initial (history, choices) outcome := by
  simp [wireReplay, wireReplayWith, clean, Data.TypedExec.atomic, WireHistory.observedStep_eq]

theorem wireOutcomesWithAt_iff {maxBulkLen : Nat} {Req Err HandlerError : Type}
    {decodeArgv : List Bytes → Except Err Req}
    (step typed : State.Atomic Data.Store Req (Except HandlerError Data.Reply)) (agrees : step = typed)
    (initial : Data.Store) (clients : List ClientLog) (reply : Nat → FrameReply HandlerError)
    (outcome : Outcome (Action Req) (ActionReply (Except HandlerError Data.Reply)))
    {history : Completed (Action Req) (ActionReply (Except HandlerError Data.Reply))}
    (clean : completeWithAt maxBulkLen decodeArgv clients reply = some history) :
    (∃ choices, wireReplayWithAt maxBulkLen decodeArgv step initial clients reply choices outcome) ↔
      Data.AdmissibleHistory.admissible (Data.TypedExec.atomicWith typed) initial history outcome :=
  Proofs.Servers.Redis.WireExec.wireOutcomesWithAt_iff step typed agrees initial clients reply outcome clean

theorem wireOutcomesWith_iff {Req Err HandlerError : Type}
    {decodeArgv : List Bytes → Except Err Req}
    (step typed : State.Atomic Data.Store Req (Except HandlerError Data.Reply)) (agrees : step = typed)
    (initial : Data.Store) (clients : List ClientLog) (reply : Nat → FrameReply HandlerError)
    (outcome : Outcome (Action Req) (ActionReply (Except HandlerError Data.Reply)))
    {history : Completed (Action Req) (ActionReply (Except HandlerError Data.Reply))}
    (clean : completeWith decodeArgv clients reply = some history) :
    (∃ choices, wireReplayWith decodeArgv step initial clients reply choices outcome) ↔
      Data.AdmissibleHistory.admissible (Data.TypedExec.atomicWith typed) initial history outcome :=
  wireOutcomesWithAt_iff (maxBulkLen := Resp.maxBulkLength) step typed agrees initial clients reply outcome clean

theorem wireOutcomes_iff (limits : Limits) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → FrameReply) (outcome : Outcome Action ActionReply)
    {history : Completed Action ActionReply} (clean : complete clients reply = some history) :
    (∃ choices, wireReplay limits initial clients reply choices outcome) ↔
      Data.AdmissibleHistory.admissible (Data.TypedExec.atomic limits) initial history outcome :=
  wireOutcomesWith_iff _ _ (WireHistory.observedStep_eq limits) initial clients reply outcome clean

/-- Each inner operation is paired with its queued frame ID at the same position. -/
theorem occurrences_exact {Req Resp : Type} (batch : Batch Req) (replies : List Resp)
    (lengths : batch.fifo.length = replies.length) :
    (batch.occurrences replies).map Prod.fst = batch.queued.map Invocation.id ∧
      (batch.occurrences replies).map Prod.snd = Data.TypedExec.batchLog batch.fifo replies :=
  Proofs.Servers.Redis.WireExec.occurrences_exact batch replies lengths

theorem replay_execWithAt {maxBulkLen : Nat} {Req Err HandlerError : Type} {decodeArgv : List Bytes → Except Err Req}
    {frames : Nat → Bytes → List Slot → History Req → Prop}
    (exactLog : ∀ client bytes slots calls,
      WireHistory.decodeLogWithAt maxBulkLen decodeArgv client bytes slots = some calls ↔
        frames client bytes slots calls)
    {step typed : State.Atomic Data.Store Req (Except HandlerError Data.Reply)} (sameStep : step = typed)
    {initial final : Data.Store} {clients : List ClientLog}
    {reply : Nat → FrameReply HandlerError} {choices : List Nat}
    {front back : List (State.Op (Action Req) (ActionReply (Except HandlerError Data.Reply)))}
    {batch : Batch Req} {replies : List (Except HandlerError Data.Reply)} {log : ClientLog}
    {beforeSlots queuedSlots afterSlots : List Slot} {unbatchedBefore unbatchedAfter : History Req}
    (member : log ∈ clients)
    (layout : log.layout = .transaction beforeSlots batch.multi queuedSlots batch.exec afterSlots)
    (source : DecodesWithAt maxBulkLen frames log.client log.bytes
      (.transaction beforeSlots batch.multi queuedSlots batch.exec afterSlots)
      ⟨unbatchedBefore, some batch, unbatchedAfter⟩)
    (h : wireReplayWithAt maxBulkLen decodeArgv step initial clients reply choices
      (front ++ ⟨batch.exec.id, .exec batch.fifo, .exec replies⟩ :: back, final)) :
    reply batch.multi.id = .multiOK ∧ (∀ slot ∈ queuedSlots, reply slot.id = .queued) ∧
      reply batch.exec.id = .exec replies ∧
      ∃ before after, State.Legal (Data.TypedExec.atomicWith typed) initial front before ∧
        (batch.occurrences replies).map Prod.fst = queuedSlots.map Slot.id ∧
        ((batch.occurrences replies).map Prod.snd).map State.Op.req = batch.fifo ∧
        ((batch.occurrences replies).map Prod.snd).map State.Op.resp = replies ∧
        State.Legal typed before ((batch.occurrences replies).map Prod.snd) after ∧
        State.Legal (Data.TypedExec.atomicWith typed) after back final :=
  Proofs.Servers.Redis.WireExec.replay_execWithAt exactLog sameStep member layout source h

theorem replay_execWith {Req Err HandlerError : Type} {decodeArgv : List Bytes → Except Err Req}
    {frames : Nat → Bytes → List Slot → History Req → Prop}
    (exactLog : ∀ client bytes slots calls,
      WireHistory.decodeLogWith decodeArgv client bytes slots = some calls ↔
        frames client bytes slots calls)
    {step typed : State.Atomic Data.Store Req (Except HandlerError Data.Reply)} (sameStep : step = typed)
    {initial final : Data.Store} {clients : List ClientLog}
    {reply : Nat → FrameReply HandlerError} {choices : List Nat}
    {front back : List (State.Op (Action Req) (ActionReply (Except HandlerError Data.Reply)))}
    {batch : Batch Req} {replies : List (Except HandlerError Data.Reply)} {log : ClientLog}
    {beforeSlots queuedSlots afterSlots : List Slot} {unbatchedBefore unbatchedAfter : History Req}
    (member : log ∈ clients)
    (layout : log.layout = .transaction beforeSlots batch.multi queuedSlots batch.exec afterSlots)
    (source : DecodesWith frames log.client log.bytes
      (.transaction beforeSlots batch.multi queuedSlots batch.exec afterSlots)
      ⟨unbatchedBefore, some batch, unbatchedAfter⟩)
    (h : wireReplayWith decodeArgv step initial clients reply choices
      (front ++ ⟨batch.exec.id, .exec batch.fifo, .exec replies⟩ :: back, final)) :
    reply batch.multi.id = .multiOK ∧ (∀ slot ∈ queuedSlots, reply slot.id = .queued) ∧
      reply batch.exec.id = .exec replies ∧
      ∃ before after, State.Legal (Data.TypedExec.atomicWith typed) initial front before ∧
        (batch.occurrences replies).map Prod.fst = queuedSlots.map Slot.id ∧
        ((batch.occurrences replies).map Prod.snd).map State.Op.req = batch.fifo ∧
        ((batch.occurrences replies).map Prod.snd).map State.Op.resp = replies ∧
        State.Legal typed before ((batch.occurrences replies).map Prod.snd) after ∧
        State.Legal (Data.TypedExec.atomicWith typed) after back final :=
  replay_execWithAt (maxBulkLen := Resp.maxBulkLength) exactLog sameStep member layout source h

/-- Expand a replayed EXEC from a decoded client log into its contiguous typed
handler segment, with the framed occurrence IDs, concrete replies and final store. -/
theorem replay_exec {limits : Limits} {initial final : Data.Store} {clients : List ClientLog}
    {reply : Nat → FrameReply} {choices : List Nat} {front back : List (State.Op Action ActionReply)}
    {batch : Batch} {replies : List Response} {log : ClientLog}
    {beforeSlots queuedSlots afterSlots : List Slot} {unbatchedBefore unbatchedAfter : History Request}
    (member : log ∈ clients)
    (layout : log.layout = .transaction beforeSlots batch.multi queuedSlots batch.exec afterSlots)
    (source : Decodes log.client log.bytes
      (.transaction beforeSlots batch.multi queuedSlots batch.exec afterSlots)
      ⟨unbatchedBefore, some batch, unbatchedAfter⟩)
    (h : wireReplay limits initial clients reply choices
      (front ++ ⟨batch.exec.id, .exec batch.fifo, .exec replies⟩ :: back, final)) :
    reply batch.multi.id = .multiOK ∧ (∀ slot ∈ queuedSlots, reply slot.id = .queued) ∧
      reply batch.exec.id = .exec replies ∧
      ∃ before after, State.Legal (Data.TypedExec.atomic limits) initial front before ∧
        (batch.occurrences replies).map Prod.fst = queuedSlots.map Slot.id ∧
        ((batch.occurrences replies).map Prod.snd).map State.Op.req = batch.fifo ∧
        ((batch.occurrences replies).map Prod.snd).map State.Op.resp = replies ∧
        State.Legal (Data.AdmissibleHistory.atomic limits) before
          ((batch.occurrences replies).map Prod.snd) after ∧
        State.Legal (Data.TypedExec.atomic limits) after back final :=
  replay_execWith WireHistory.decodeLog_iff (WireHistory.observedStep_eq limits) member layout source h

end Silmaril.Servers.Redis.WireExec
