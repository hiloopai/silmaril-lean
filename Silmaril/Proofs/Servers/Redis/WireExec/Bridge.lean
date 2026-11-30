module

public import Silmaril.Servers.Redis.WireExec.Defs
public import Silmaril.Servers.Redis.Data.TypedExec.Thms
public import Batteries.Data.List.Basic
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.Wire.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.WireExec

open Silmaril.Servers Silmaril.Servers.Redis Silmaril.Servers.Redis.WireExec
open WireHistory (Request Slot)
open Data (Limits Response)
open Data.AdmissibleHistory (Completed Outcome)
open Data.TypedExec (Action ActionReply)

variable {Req Err : Type} {decodeArgv : List Bytes → Except Err Req}
  {maxBulkLen : Nat} {parses : List Bytes → Req → Prop} {frames : Nat → Bytes → List Slot → History Req → Prop}

theorem control_readAt_iff {maxBulkLen : Nat} (control : Control) (bytes rest : Bytes) :
    control.readAt maxBulkLen bytes = some rest ↔ control.PrefixAt maxBulkLen bytes rest := by
  constructor
  · intro h
    cases framed : Wire.readFrameAt maxBulkLen bytes with
    | error reason => simp [Control.readAt, framed] at h
    | ok result =>
      obtain ⟨argv, tail⟩ := result
      rcases argv with _ | ⟨word, _ | ⟨arg, args⟩⟩
      · simp [Control.readAt, framed] at h
      · by_cases token : foldName word = control.token
        · have same : tail = rest := by simpa [Control.readAt, framed, token] using h
          subst tail
          obtain ⟨wire, frame, joined⟩ := (Wire.readFrameAt_iff ..).mp framed
          exact ⟨wire, word, frame, token, joined⟩
        · simp [Control.readAt, framed, token] at h
      · simp [Control.readAt, framed] at h
  · rintro ⟨wire, word, frame, token, joined⟩
    have framed := (Wire.readFrameAt_iff maxBulkLen bytes [word] rest).mpr ⟨wire, frame, joined⟩
    simp [Control.readAt, framed, token]

private theorem decodePrefixWithAt_parse_iff
    (agrees : ∀ argv request, decodeArgv argv = .ok request ↔ parses argv request)
    (client : Nat) (bytes : Bytes) (slots : List Slot)
    (calls : History Req) (rest : Bytes) :
    decodePrefixWithAt maxBulkLen decodeArgv client bytes slots = some (calls, rest) ↔
      CommandPrefixWith (WireHistory.DecodesWithAt maxBulkLen parses) client bytes slots calls rest := by
  constructor
  · induction slots generalizing bytes calls rest with
    | nil =>
      rintro ⟨rfl⟩
      exact ⟨[], .nil, rfl⟩
    | cons slot slots ih =>
      unfold decodePrefixWithAt
      cases framing : Wire.readFrameAt maxBulkLen bytes with
      | error reason => simp
      | ok result =>
        obtain ⟨argv, tail⟩ := result
        cases parsed : decodeArgv argv with
        | error reason => simp [parsed, Except.toOption]
        | ok request =>
          cases prefixResult : decodePrefixWithAt maxBulkLen decodeArgv client tail slots with
          | none => simp [parsed, Except.toOption, prefixResult, bind, Option.bind]
          | some result =>
            obtain ⟨decoded, suffix⟩ := result
            simp only [parsed, Except.toOption, prefixResult, bind, Option.bind, pure]
            rintro ⟨rfl⟩
            obtain ⟨wire, frame, rfl⟩ := (Wire.readFrameAt_iff ..).mp framing
            obtain ⟨frames, decodes, rfl⟩ := ih _ _ _ prefixResult
            exact ⟨wire ++ frames, .cons frame ((agrees ..).mp parsed) decodes,
              (List.append_assoc ..).symm⟩
  · rintro ⟨frames, h, rfl⟩
    induction h with
    | nil => rfl
    | @cons wire argv request frames slot slots calls frame parsed _ ih =>
      have framed := (Wire.readFrameAt_iff maxBulkLen (wire ++ (frames ++ rest)) argv (frames ++ rest)).mpr
        ⟨wire, frame, rfl⟩
      simp [List.append_assoc, decodePrefixWithAt, framed,
        (agrees ..).mpr parsed, ih, invoke, Except.toOption, bind, Option.bind, pure]

theorem decodePrefixWithAt_iff
    (exactLog : ∀ client bytes slots calls,
      WireHistory.decodeLogWithAt maxBulkLen decodeArgv client bytes slots = some calls ↔
        frames client bytes slots calls)
    (client : Nat) (bytes : Bytes) (slots : List Slot) (calls : History Req) (rest : Bytes) :
    decodePrefixWithAt maxBulkLen decodeArgv client bytes slots = some (calls, rest) ↔
      CommandPrefixWith frames client bytes slots calls rest := by
  have agrees (argv : List Bytes) (request : Req) :
      decodeArgv argv = .ok request ↔ decodeArgv argv = .ok request := Iff.rfl
  rw [decodePrefixWithAt_parse_iff agrees]
  simp only [CommandPrefixWith, ← WireHistory.decodeLogWithAt_iff agrees, exactLog]

theorem decodeClientWithAt_iff
    (exactLog : ∀ client bytes slots calls,
      WireHistory.decodeLogWithAt maxBulkLen decodeArgv client bytes slots = some calls ↔
        frames client bytes slots calls)
    (log : ClientLog) (decoded : Decoded Req) :
    decodeClientWithAt maxBulkLen decodeArgv log = some decoded ↔
      DecodesWithAt maxBulkLen frames log.client log.bytes log.layout decoded := by
  obtain ⟨client, bytes, layout⟩ := log
  cases layout with
  | commands slots =>
    change (WireHistory.decodeLogWithAt maxBulkLen decodeArgv client bytes slots).bind (fun calls => some ⟨calls, none, []⟩)
      = some decoded ↔ DecodesWithAt maxBulkLen frames client bytes (.commands slots) decoded
    simp only [Option.bind_eq_some_iff, Option.some.injEq, exactLog]
    constructor
    · rintro ⟨calls, framed, rfl⟩
      exact .commands framed
    · intro h
      cases h with
      | commands framed => exact ⟨_, framed, rfl⟩
  | transaction before multi queued exec after =>
    constructor
    · simp only [decodeClientWithAt, bind, Option.bind_eq_some_iff, pure, Option.some.injEq]
      rintro ⟨⟨front, atMulti⟩, hFront, atQueue, hMulti,
        ⟨fifo, atExec⟩, hFifo, atAfter, hExec, back, hBack, rfl⟩
      exact .transaction ((decodePrefixWithAt_iff exactLog ..).mp hFront) ((control_readAt_iff ..).mp hMulti)
        ((decodePrefixWithAt_iff exactLog ..).mp hFifo) ((control_readAt_iff ..).mp hExec)
        ((exactLog ..).mp hBack)
    · intro h
      cases h with
      | transaction front multi fifo exec back =>
        simp [decodeClientWithAt, (decodePrefixWithAt_iff exactLog ..).mpr front, (control_readAt_iff ..).mpr multi,
          (decodePrefixWithAt_iff exactLog ..).mpr fifo, (control_readAt_iff ..).mpr exec,
          (exactLog ..).mpr back, bind, Option.bind, pure]

theorem prefix_slotsWithAt
    (exactLog : ∀ client bytes slots calls,
      WireHistory.decodeLogWithAt maxBulkLen decodeArgv client bytes slots = some calls ↔
        frames client bytes slots calls)
    {client : Nat} {bytes rest : Bytes} {slots : List Slot} {calls : History Req}
    (h : CommandPrefixWith frames client bytes slots calls rest) :
    calls.map (fun call => (⟨call.id, call.invoked, call.returned⟩ : Slot)) = slots := by
  obtain ⟨wire, framed, rfl⟩ := h
  have decoded := (exactLog ..).mpr framed
  have agrees (argv : List Bytes) (request : Req) :
      decodeArgv argv = .ok request ↔ decodeArgv argv = .ok request := Iff.rfl
  have source := (WireHistory.decodeLogWithAt_iff agrees client wire slots calls).mp decoded
  clear framed decoded
  induction source with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

private theorem decodeCallsWithAt_iff
    (exactLog : ∀ client bytes slots calls,
      WireHistory.decodeLogWithAt maxBulkLen decodeArgv client bytes slots = some calls ↔
        frames client bytes slots calls) (clients : List ClientLog) (calls : List (History (Action Req))) :
    clients.mapM (fun log => (decodeClientWithAt maxBulkLen decodeArgv log).map (Decoded.calls log.client)) = some calls ↔
      List.Forall₂ (fun log actions => ∃ decoded,
        DecodesWithAt maxBulkLen frames log.client log.bytes log.layout decoded ∧ actions = decoded.calls log.client)
        clients calls := by
  induction clients generalizing calls with
  | nil =>
    cases calls <;> simp [pure]
  | cons log clients ih =>
    cases calls with
    | nil =>
      simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure]
      refine ⟨?_, fun h => by cases h⟩
      rintro ⟨_, _, _, _, h⟩
      cases h
    | cons head tail =>
      simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
        pure, Option.some.injEq, List.cons.injEq, decodeClientWithAt_iff exactLog, ih, List.forall₂_cons]
      constructor
      · rintro ⟨_, ⟨decoded, framed, rfl⟩, _, rest, rfl, rfl⟩
        exact ⟨⟨decoded, framed, rfl⟩, rest⟩
      · rintro ⟨⟨decoded, framed, rfl⟩, rest⟩
        exact ⟨_, ⟨decoded, framed, rfl⟩, _, rest, rfl, rfl⟩

theorem completeWithAt_iff {HandlerError : Type}
    (exactLog : ∀ client bytes slots calls,
      WireHistory.decodeLogWithAt maxBulkLen decodeArgv client bytes slots = some calls ↔
        frames client bytes slots calls)
    (clients : List ClientLog) (reply : Nat → FrameReply HandlerError)
    (history : Completed (Action Req) (ActionReply (Except HandlerError Data.Reply))) :
    completeWithAt maxBulkLen decodeArgv clients reply = some history ↔
      Clean clients reply ∧ ∃ calls,
        List.Forall₂ (fun log actions => ∃ decoded,
          DecodesWithAt maxBulkLen frames log.client log.bytes log.layout decoded ∧ actions = decoded.calls log.client)
          clients calls ∧ history = ⟨calls.flatten, FrameReply.actionReply ∘ reply⟩ := by
  by_cases clean : Clean clients reply
  · simp only [completeWithAt, clean, ite_true, bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq, decodeCallsWithAt_iff exactLog, true_and]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  · simp [completeWithAt, clean]

theorem observedAtomic_eq (limits : Limits) : observedAtomic limits = Data.TypedExec.atomic limits := by
  simp [observedAtomic, Data.TypedExec.atomic, WireHistory.observedStep_eq]

theorem wireOutcomesWithAt_iff {HandlerError : Type}
    (step typed : State.Atomic Data.Store Req (Except HandlerError Data.Reply)) (agrees : step = typed)
    (initial : Data.Store) (clients : List ClientLog) (reply : Nat → FrameReply HandlerError)
    (outcome : Outcome (Action Req) (ActionReply (Except HandlerError Data.Reply)))
    {history : Completed (Action Req) (ActionReply (Except HandlerError Data.Reply))}
    (clean : completeWithAt maxBulkLen decodeArgv clients reply = some history) :
    (∃ choices, wireReplayWithAt maxBulkLen decodeArgv step initial clients reply choices outcome) ↔
      Data.AdmissibleHistory.admissible (Data.TypedExec.atomicWith typed) initial history outcome := by
  obtain ⟨log, final⟩ := outcome
  simpa [wireReplayWithAt, clean, agrees] using
    show (∃ choices, Data.AdmissibleHistory.replay (Data.TypedExec.atomicWith typed)
        initial (history, choices) (log, final)) ↔
        Data.AdmissibleHistory.admissible (Data.TypedExec.atomicWith typed)
          initial history (log, final) from
      ⟨fun ⟨_, replay⟩ => Data.AdmissibleHistory.replay_sound replay,
        Data.AdmissibleHistory.replay_complete⟩

theorem occurrences_exact {Req Resp : Type} (batch : Batch Req) (replies : List Resp)
    (lengths : batch.fifo.length = replies.length) :
    (batch.occurrences replies).map Prod.fst = batch.queued.map Invocation.id ∧
      (batch.occurrences replies).map Prod.snd = Data.TypedExec.batchLog batch.fifo replies := by
  have same : (batch.queued.map Invocation.id).length =
      (Data.TypedExec.batchLog batch.fifo replies).length := by
    simp [Data.TypedExec.batchLog, ← lengths, Batch.fifo]
  exact ⟨List.map_fst_zip same.le, List.map_snd_zip same.ge⟩

theorem replay_execWithAt {HandlerError : Type}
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
        State.Legal (Data.TypedExec.atomicWith typed) after back final := by
  have queueIds : batch.queued.map Invocation.id = queuedSlots.map Slot.id := by
    obtain ⟨multiSlot, queuedCalls, execSlot⟩ := batch
    cases source with
    | transaction _ _ fifo _ _ =>
      simpa [List.map_map, Function.comp_def] using congrArg (List.map Slot.id) (prefix_slotsWithAt exactLog fifo)
  obtain ⟨history, clean, replay⟩ := h
  obtain ⟨⟨_, _, cleanLogs⟩, _, _, rfl⟩ := (completeWithAt_iff exactLog ..).mp clean
  have tags := (cleanLogs log member).2
  rw [layout] at tags
  simp only [Layout.acceptsReplies, Bool.and_eq_true, List.all_eq_true] at tags
  have multiOK : reply batch.multi.id = .multiOK := by
    cases seen : reply batch.multi.id <;> simp_all [FrameReply.isMultiOK]
  have queued (slot : Slot) (mem : slot ∈ queuedSlots) : reply slot.id = .queued := by
    have tag := tags.1.1.2 slot mem
    cases seen : reply slot.id <;> simp_all [FrameReply.isQueued]
  rw [sameStep] at replay
  obtain ⟨_, _, _, agrees, legal⟩ := Data.AdmissibleHistory.replay_sound replay
  have projection := agrees ⟨batch.exec.id, .exec batch.fifo, .exec replies⟩ (by simp)
  have execReply : reply batch.exec.id = .exec replies := by
    cases seen : reply batch.exec.id <;>
      simp_all [Function.comp_def, FrameReply.actionReply]
  obtain ⟨before, after, ranFront, lengths, ranBatch, ranBack⟩ :=
    (Data.TypedExec.legal_execWith_iff ..).mp legal
  obtain ⟨ids, inner⟩ := occurrences_exact _ _ lengths
  obtain ⟨requests, responses⟩ := Data.TypedExec.batchLog_exact lengths
  exact ⟨multiOK, queued, execReply, before, after, ranFront, ids.trans queueIds,
    inner ▸ requests, inner ▸ responses, inner ▸ ranBatch, ranBack⟩

end Silmaril.Proofs.Servers.Redis.WireExec
