module

public import Silmaril.Servers.Redis.WireHistory.Defs
import Silmaril.Proofs.Servers.Redis.WireHistory.Router
import Silmaril.Servers.Redis.Wire.Thms
import Silmaril.Servers.Redis.Data.AdmissibleHistory.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.WireHistory

open Silmaril.Servers Silmaril.Servers.Redis
open Silmaril.Servers.Redis.WireHistory
open Data (Limits Response)
open Data.AdmissibleHistory (Completed Outcome)

private theorem allows_exact (reply observed : Response) :
    Allows (exactReply reply) observed ↔ observed = reply := by
  cases reply <;> cases observed <;> simp [Allows, exactReply, Except.map, Data.Hash.ReplySpec.Allows]

private theorem observed_exact {request : Request} {limits : Limits} {store next : Data.Store}
    {reply : Response} {step : Response × Data.Store}
    (fixed : ∀ choice, stepWith limits store request choice =
      some (exactReply step.1, step.2)) :
    observedStep limits store request reply next ↔ step = (reply, next) := by
  constructor
  · rintro ⟨choice, spec, found, allowed⟩
    obtain ⟨rfl, updated⟩ := Prod.mk.inj (Option.some.inj ((fixed choice).symm.trans found))
    exact Prod.ext ((allows_exact ..).mp allowed).symm updated
  · rintro rfl
    exact ⟨[], exactReply reply, fixed [], (allows_exact ..).mpr rfl⟩

theorem observedStep_eq (limits : Limits) :
    observedStep limits = Data.AdmissibleHistory.atomic limits := by
  funext store request reply next
  apply propext
  rcases request with ((request | request) | request) | request
  · change observedStep limits store (ofList request) reply next ↔
      Data.Sequential.step limits store request = (reply, next)
    have agrees : Data.Sequential.step limits store request = Data.Lists.step limits store request := by
      cases request <;> rfl
    rw [agrees]
    exact observed_exact (fun _ => rfl)
  · change observedStep limits store (ofHash (.inl request)) reply next ↔
      Data.Hash.atomic store request reply next
    simp only [observedStep, ofHash, stepWith, HashArgv.step, Data.Hash.atomic]
    cases Data.Hash.execute store request with
    | error reason =>
      cases reply <;> simp [Allows, eq_comm, and_comm]
    | ok result =>
      obtain ⟨spec, updated⟩ := result
      cases reply <;> simp [Allows, eq_comm, and_comm]
  · change observedStep limits store (ofHash (.inr request)) reply next ↔
      Data.Hash.Counted.step store request = (reply, next)
    exact observed_exact (fun _ => rfl)
  · change observedStep limits store (ofSet request) reply next ↔
      Data.Sets.atomic store request reply next
    unfold observedStep stepWith Data.Sets.atomic
    apply exists_congr
    intro choice
    cases stepped : Data.Sets.stepWith store request choice with
    | none => simp [stepped]
    | some result =>
      obtain ⟨response, updated⟩ := result
      simp [stepped, allows_exact, eq_comm, and_comm]

theorem driveFrame_observed_iff (limits : Limits) (store next : Data.Store)
    (id : Nat) (bytes rest : Bytes) (request : Request) (reply : Response) :
    (∃ choice spec, driveFrameWith limits store id bytes choice =
        some (.ok (.executed ⟨id, request, spec⟩, rest), next) ∧ Allows spec reply) ↔
      ∃ wire argv, Wire.Frame wire argv ∧ bytes = wire ++ rest ∧ Parses argv request ∧
        Data.AdmissibleHistory.atomic limits store request reply next := by
  rw [← observedStep_eq]
  constructor
  · rintro ⟨choice, spec, executed, allowed⟩
    obtain ⟨wire, argv, framed, joined, parsed, stepped⟩ :=
      (driveFrameWith_executed_iff ..).mp executed
    exact ⟨wire, argv, framed, joined, parsed, choice, spec, stepped, allowed⟩
  · rintro ⟨wire, argv, framed, joined, parsed, choice, spec, stepped, allowed⟩
    exact ⟨choice, spec, (driveFrameWith_executed_iff ..).mpr
      ⟨wire, argv, framed, joined, parsed, stepped⟩, allowed⟩

theorem decodeLogUsingAt_iff {maxBulkLen : Nat} {Req Err : Type}
    {decode : List Bytes → Bytes → Bytes → Except Err Req} {parses : Bytes → List Bytes → Req → Prop}
    (agrees : ∀ argv frame rest request, decode argv (frame ++ rest) rest = .ok request ↔ parses frame argv request)
    (client : Nat) (bytes : Bytes) (slots : List Slot) (calls : History Req) :
    decodeLogUsingAt maxBulkLen decode client bytes slots = some calls ↔
      DecodesUsingAt maxBulkLen parses client bytes slots calls := by
  constructor
  · induction slots generalizing bytes calls with
    | nil =>
      cases bytes with
      | nil =>
        rintro ⟨rfl⟩
        exact .nil
      | cons byte bytes => simp [decodeLogUsingAt, List.isEmpty]
    | cons slot slots ih =>
      unfold decodeLogUsingAt
      cases frame : Wire.readFrameAt maxBulkLen bytes with
      | error reason => simp
      | ok result =>
        obtain ⟨argv, rest⟩ := result
        cases argvResult : decode argv bytes rest with
        | error reason => simp [argvResult, Except.toOption]
        | ok request =>
          cases tail : decodeLogUsingAt maxBulkLen decode client rest slots with
          | none => simp [argvResult, Except.toOption, bind, Option.bind, tail]
          | some decoded =>
            simp only [argvResult, Except.toOption, bind, Option.bind, tail, pure]
            rintro ⟨rfl⟩
            obtain ⟨wire, framed, rfl⟩ := (Wire.readFrameAt_iff ..).mp frame
            exact .cons framed ((agrees ..).mp argvResult) (ih _ _ tail)
  · intro clean
    induction clean with
    | nil => rfl
    | @cons wire argv _ rest _ _ _ framed parsed _ ih =>
      have frame := (Wire.readFrameAt_iff maxBulkLen (wire ++ rest) argv rest).mpr ⟨wire, framed, rfl⟩
      simp [decodeLogUsingAt, frame, (agrees ..).mpr parsed, Except.toOption, ih, bind, Option.bind, pure]

theorem decodeLogWithAt_iff {maxBulkLen : Nat} {Req Err : Type} {decodeArgv : List Bytes → Except Err Req}
    {parses : List Bytes → Req → Prop}
    (agrees : ∀ argv request, decodeArgv argv = .ok request ↔ parses argv request)
    (client : Nat) (bytes : Bytes) (slots : List Slot) (calls : History Req) :
    decodeLogWithAt maxBulkLen decodeArgv client bytes slots = some calls ↔
      DecodesWithAt maxBulkLen parses client bytes slots calls :=
  decodeLogUsingAt_iff (fun argv _ _ request => agrees argv request) client bytes slots calls

theorem decodeLog_iff (client : Nat) (bytes : Bytes) (slots : List Slot) (calls : History Request) :
    decodeLog client bytes slots = some calls ↔ Decodes client bytes slots calls := by
  rw [decodeLog, decodeLogWithAt_iff decode_iff]
  constructor
  · intro framed
    induction framed with
    | nil => exact .nil
    | cons framed parsed _ ih => exact .cons framed parsed ih
  · intro framed
    induction framed with
    | nil => exact .nil
    | cons framed parsed _ ih => exact .cons framed parsed ih

private theorem decodeLogWith_slots {maxBulkLen : Nat} {Req Err : Type} {decodeArgv : List Bytes → Except Err Req}
    {client : Nat} {bytes : Bytes} {slots : List Slot} {calls : History Req}
    (decoded : decodeLogWithAt maxBulkLen decodeArgv client bytes slots = some calls) :
    calls.map Invocation.id = slots.map Slot.id := by
  have exactLog := decodeLogWithAt_iff (maxBulkLen := maxBulkLen) (decodeArgv := decodeArgv) (fun _ _ => Iff.rfl) client bytes slots calls
  have source := exactLog.mp decoded
  clear decoded exactLog
  induction source with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

private theorem completeWith_slots {maxBulkLen : Nat} {Req Err Resp : Type} {decodeArgv : List Bytes → Except Err Req}
    {clients : List ClientLog} {reply : Nat → Resp} {history : Completed Req Resp}
    (completed : completeWithAt maxBulkLen decodeArgv clients reply = some history) :
    history.calls.map Invocation.id = clients.flatMap (fun log => log.slots.map Slot.id) := by
  have flatten {logs : List (History Req)} (h : clients.mapM (fun log =>
      if log.slots.Pairwise (fun first second => first.invoked < second.invoked) then
        decodeLogWithAt maxBulkLen decodeArgv log.client log.bytes log.slots else none) = some logs) :
      logs.flatten.map Invocation.id = clients.flatMap (fun log => log.slots.map Slot.id) := by
    clear completed
    induction clients generalizing logs with
    | nil =>
      simp [pure] at h
      subst logs
      rfl
    | cons log tail ih =>
      by_cases order : log.slots.Pairwise (fun first second => first.invoked < second.invoked)
      · simp only [List.mapM_cons, order, ite_true, bind, Option.bind_eq_some_iff, pure,
          Option.some.injEq] at h
        obtain ⟨head, parsed, rest, scanned, rfl⟩ := h
        simp [decodeLogWith_slots parsed, ih scanned]
      · simp [List.mapM_cons, order, bind, Option.bind] at h
  unfold completeWithAt at completed
  split at completed
  · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at completed
    obtain ⟨logs, framed, rfl⟩ := completed
    exact flatten framed
  · cases completed

theorem replayWith_occurrencesAt {maxBulkLen : Nat} {Req Err Resp : Type} {decodeArgv : List Bytes → Except Err Req}
    {step : State.Atomic Data.Store Req Resp} {initial final : Data.Store} {clients : List ClientLog}
    {reply : Nat → Resp} {choices : List Nat} {log : List (State.Op Req Resp)}
    (ran : wireReplayWithAt maxBulkLen decodeArgv step initial clients reply choices (log, final)) :
    (log.map State.Op.id).Perm (clients.flatMap (fun client => client.slots.map Slot.id)) := by
  obtain ⟨history, completed, ran⟩ := ran
  obtain ⟨order, sc, scheduled, _, _⟩ := Data.AdmissibleHistory.replay_sound ran
  have ids := congrArg (List.map Prod.fst) scheduled
  simp only [List.map_map, Function.comp_def, History.schedule] at ids
  rw [ids, ← completeWith_slots completed]
  exact sc.2.1.map Invocation.id

theorem wireOutcomesWithAt_iff {maxBulkLen : Nat} {Req Err Resp : Type} {decodeArgv : List Bytes → Except Err Req}
    (step typed : State.Atomic Data.Store Req Resp) (agrees : step = typed)
    (initial : Data.Store) (clients : List ClientLog) (reply : Nat → Resp)
    (outcome : Outcome Req Resp) :
    (∃ choices, wireReplayWithAt maxBulkLen decodeArgv step initial clients reply choices outcome) ↔
      ∃ history, completeWithAt maxBulkLen decodeArgv clients reply = some history ∧
        Data.AdmissibleHistory.admissible typed initial history outcome := by
  obtain ⟨log, final⟩ := outcome
  simp only [wireReplayWithAt, agrees]
  constructor
  · rintro ⟨_, history, clean, replayed⟩
    exact ⟨history, clean, Data.AdmissibleHistory.replay_sound replayed⟩
  · rintro ⟨history, clean, allowed⟩
    obtain ⟨choices, replayed⟩ := Data.AdmissibleHistory.replay_complete allowed
    exact ⟨choices, history, clean, replayed⟩

theorem wireReplay_iff (limits : Limits) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → Response) (choices : List Nat) (outcome : Outcome Request Response)
    {history : Completed Request Response} (clean : complete clients reply = some history) :
    wireReplay limits initial clients reply choices outcome ↔
      Data.AdmissibleHistory.replay (Data.AdmissibleHistory.atomic limits)
        initial (history, choices) outcome := by
  simp [wireReplay, clean, observedStep_eq]

theorem wireOutcomes_iff (limits : Limits) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → Response) (outcome : Outcome Request Response)
    {history : Completed Request Response} (clean : complete clients reply = some history) :
    (∃ choices, wireReplay limits initial clients reply choices outcome) ↔
      Data.AdmissibleHistory.admissible (Data.AdmissibleHistory.atomic limits)
        initial history outcome := by
  obtain ⟨log, final⟩ := outcome
  constructor
  · rintro ⟨choices, replayed⟩
    exact Data.AdmissibleHistory.replay_sound
      ((wireReplay_iff limits initial clients reply choices (log, final) clean).mp replayed)
  · intro admissible
    obtain ⟨choices, replayed⟩ := Data.AdmissibleHistory.replay_complete admissible
    exact ⟨choices, (wireReplay_iff limits initial clients reply choices (log, final) clean).mpr replayed⟩

end Silmaril.Proofs.Servers.Redis.WireHistory
