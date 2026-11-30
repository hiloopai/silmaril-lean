module

public import Silmaril.Servers.Redis.WireExec.Lcs.Defs
import Silmaril.Proofs.Servers.Redis.WireExec.Lcs.Fifo
import Silmaril.Servers.Redis.WireExec.Thms
import Silmaril.Servers.Redis.WireHistory.Lcs.Thms

public section

namespace Silmaril.Servers.Redis.WireExec.Lcs

open Data.Lcs (Config)
open WireHistory (Slot)
open Data.AdmissibleHistory (Completed Outcome)

theorem decodeClient_iff (config : Config) (log : ClientLog) (decoded : Decoded) :
    decodeClient config log = some decoded ↔ Decodes config log.client log.bytes log.layout decoded :=
  decodeClientWithAt_iff (WireHistory.Lcs.decodeLog_iff config) log decoded

theorem complete_iff (config : Config) (clients : List ClientLog) (reply : Nat → FrameReply)
    (history : Completed Action ActionReply) :
    complete config clients reply = some history ↔
      Clean clients reply ∧ ∃ calls,
        List.Forall₂ (fun log actions => ∃ decoded,
          Decodes config log.client log.bytes log.layout decoded ∧ actions = decoded.calls log.client)
          clients calls ∧ history = ⟨calls.flatten, FrameReply.actionReply ∘ reply⟩ :=
  completeWithAt_iff (WireHistory.Lcs.decodeLog_iff config) clients reply history

/-- A fixed schedule yields the same identified outer log, concrete replies and
entire final store as the typed singleton/FIFO handler. -/
theorem wireReplay_iff (config : Config) (sparseMaxBytes : Nat) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → FrameReply) (choices : List Nat) (outcome : Outcome Action ActionReply)
    {history : Completed Action ActionReply} (clean : complete config clients reply = some history) :
    wireReplay config sparseMaxBytes initial clients reply choices outcome ↔
      Data.AdmissibleHistory.replay (atomic config sparseMaxBytes) initial (history, choices) outcome := by
  simp [wireReplay, wireReplayWithAt, clean, atomic, WireHistory.Lcs.observedStep_eq]

theorem wireOutcomes_iff (config : Config) (sparseMaxBytes : Nat) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → FrameReply) (outcome : Outcome Action ActionReply)
    {history : Completed Action ActionReply} (clean : complete config clients reply = some history) :
    (∃ choices, wireReplay config sparseMaxBytes initial clients reply choices outcome) ↔
      Data.AdmissibleHistory.admissible (atomic config sparseMaxBytes) initial history outcome :=
  wireOutcomesWithAt_iff _ _ (WireHistory.Lcs.observedStep_eq config sparseMaxBytes)
    initial clients reply outcome clean

/-- Expand a replayed EXEC from a decoded client log into its contiguous typed
handler segment, with the framed occurrence IDs, concrete replies and final store. -/
theorem replay_exec {config : Config} {sparseMaxBytes : Nat} {initial final : Data.Store} {clients : List ClientLog}
    {reply : Nat → FrameReply} {choices : List Nat} {front back : List (State.Op Action ActionReply)}
    {batch : Batch Request} {replies : List Response} {log : ClientLog}
    {beforeSlots queuedSlots afterSlots : List Slot} {unbatchedBefore unbatchedAfter : History Request}
    (member : log ∈ clients)
    (layout : log.layout = .transaction beforeSlots batch.multi queuedSlots batch.exec afterSlots)
    (source : Decodes config log.client log.bytes
      (.transaction beforeSlots batch.multi queuedSlots batch.exec afterSlots)
      ⟨unbatchedBefore, some batch, unbatchedAfter⟩)
    (h : wireReplay config sparseMaxBytes initial clients reply choices
      (front ++ ⟨batch.exec.id, .exec batch.fifo, .exec replies⟩ :: back, final)) :
    reply batch.multi.id = .multiOK ∧ (∀ slot ∈ queuedSlots, reply slot.id = .queued) ∧
      reply batch.exec.id = .exec replies ∧
      ∃ before after, State.Legal (atomic config sparseMaxBytes) initial front before ∧
        (batch.occurrences replies).map Prod.fst = queuedSlots.map Slot.id ∧
        ((batch.occurrences replies).map Prod.snd).map State.Op.req = batch.fifo ∧
        ((batch.occurrences replies).map Prod.snd).map State.Op.resp = replies ∧
        State.Legal (WireHistory.Lcs.atomic config sparseMaxBytes) before
          ((batch.occurrences replies).map Prod.snd) after ∧
        State.Legal (atomic config sparseMaxBytes) after back final :=
  replay_execWithAt (WireHistory.Lcs.decodeLog_iff config) (WireHistory.Lcs.observedStep_eq config sparseMaxBytes)
    member layout source h

/-- LCS takes both key lookups from its original FIFO slot and leaves that
entire store available to the remaining slots, including on a handler error. -/
theorem lcs_slot_iff (config : Config) (sparseMaxBytes : Nat) (initial final : Data.Store)
    (front suffix : List (State.Op Request Response))
    (id : Nat) (request : Data.Lcs.Command) (reply : Response) :
    State.Legal (WireHistory.Lcs.atomic config sparseMaxBytes) initial
      (front ++ ⟨id, .inr request, reply⟩ :: suffix) final ↔
      ∃ before, State.Legal (WireHistory.Lcs.atomic config sparseMaxBytes) initial front before ∧
        WireHistory.Lcs.response (Data.Lcs.reply config before request) = reply ∧
        State.Legal (WireHistory.Lcs.atomic config sparseMaxBytes) before suffix final :=
  Proofs.Servers.Redis.WireExec.Lcs.lcs_slot_iff config sparseMaxBytes initial final front suffix id request reply

end Silmaril.Servers.Redis.WireExec.Lcs
