module

public import Silmaril.Servers.Redis.ClockedTransaction.Watch.Defs
public import Silmaril.Servers.Redis.ClockedTransaction.Overlap.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.ClockedTransaction.Watch

open Data (Limits)

def liftQueue : ClockedTransaction.Queue → Queue
  | .idle => .idle
  | .multi rev dirty => .multi (rev.map (·.map .handler)) dirty

def State.ofB4 (s : ClockedTransaction.State) : State :=
  ⟨s.server, fun client => liftQueue (s.queues client), .empty⟩

def liftB4Error : Transaction.Dispatch.Error ClockedTransaction.Rejection →
    Transaction.Dispatch.Error Rejection
  | .rejected reason => .rejected (.transaction reason)
  | .nestedMulti => .nestedMulti
  | .execWithoutMulti => .execWithoutMulti
  | .discardWithoutMulti => .discardWithoutMulti
  | .execAbort reason => .execAbort reason

def liftB4Reply : ClockedTransaction.Reply → Reply
  | .ok => .dispatch .ok
  | .immediate reply => .dispatch (.immediate (.handler reply))
  | .queued => .dispatch .queued
  | .exec replies => .dispatch (.exec (replies.map .handler))
  | .error reason => .dispatch (.error (liftB4Error reason))

def ExecutedSlot.erase (slot : ExecutedSlot) : Option ClockedTransaction.ExecutedSlot :=
  match slot.origin.command, slot.reply with
  | .handler handler, .handler reply =>
    some ⟨slot.origin.map (fun _ => handler), reply, slot.after⟩
  | _, _ => none

/-- A seeded B4 FIFO may be used when each executed origin belongs to the
actor and Effects admits it at its actual B4 position, including after SELECT.
Queues made by the dispatcher have the origin ownership property. -/
def BatchAdmitted (limits : Limits) (client : Nat) (s : ClockedSession.Server) :
    History ClockedTransaction.Handler → Prop
  | [] => True
  | origin :: fifo =>
    origin.client = client ∧ (∃ result, Effects.execute limits s origin = .ok result) ∧
      BatchAdmitted limits client (ClockedTransaction.execute limits s client origin.command).2 fifo

/-- This is a typed profile restriction, independent of the watched dispatch.
Unsupported commands are excluded even when they would not execute yet. -/
def B4Admitted (limits : Limits) (s : ClockedTransaction.State)
    (call : Invocation ClockedTransaction.Action) : Prop :=
  (match call.command with
  | .command handler =>
    supported handler = true ∧ (s.queues call.client = .idle →
      ∃ result, Effects.execute limits s.server (call.map fun _ => handler) = .ok result)
  | _ => True) ∧
  ∀ fifo, ClockedTransaction.execFIFO call.command (s.queues call.client) = some fifo →
    BatchAdmitted limits call.client s.server fifo

namespace Legacy

open Lifetime (Millis)
open SessionTransaction.Watch (WatchedKey)
open ClockedTransaction.Overlap.Legacy (Position liftHandler liftHandlerReply liftRejection)

abbrev Server := SessionTransaction.Watch.Server
abbrev Entry := SessionTransaction.Watch.Entry
abbrev Request := SessionTransaction.Watch.Request
abbrev Response := SessionTransaction.Watch.Response

def liftEntry (position : Position) (client : Nat) (entry : Entry) : Invocation Queued :=
  ⟨entry.1, client, (match entry.2 with
    | .transaction handler => .handler (liftHandler handler)
    | .unwatch => .unwatch), (position entry.1).1, (position entry.1).2⟩

def liftLegacyQueue (position : Position) (client : Nat) : SessionTransaction.Watch.Queue → Queue
  | .idle => .idle
  | .multi rev dirty => .multi (rev.map (liftEntry position client)) dirty

def liftDispatch (position : Position) (client : Nat) :
    SessionTransaction.Watch.DispatchRequest → Watch.Request
  | .command entry => .command (liftEntry position client entry)
  | .multi => .multi
  | .exec => .exec
  | .discard => .discard
  | .rejected reason => .rejected (.transaction (liftRejection reason))

/-- The fixed snapshot lifts persistent legacy stores. The reverse client
projection matches the legacy client's newest-first representation. The legacy
model has no order between clients watching the same key. -/
def registration (w : Listeners) (client : Nat) : SessionTransaction.Watch.Registration :=
  if w.dirty client then .dirty
  else .listening ((w.forClient client).reverse.map Registration.target)

def Agrees (position : Position) (now : Millis) (s : State) (old : Server) : Prop :=
  s.server = ClockedSession.Overlap.ofSession now old.session ∧
  (∀ client, s.queues client = liftLegacyQueue position client (old.queues client)) ∧
  (∀ r ∈ s.listeners.entries, r.stale = false) ∧
  ∀ client, registration s.listeners client = old.watches client

/-- UNWATCH's OK is represented by a distinct slot tag. The legacy reply
records the same session OK without this tag. -/
def slotReply : SlotReply → SlotReply
  | .unwatch => .handler (.session (.session .ok))
  | reply => reply

def reply : Reply → Reply
  | .dispatch (.immediate result) => .dispatch (.immediate (slotReply result))
  | .dispatch (.exec results) => .dispatch (.exec (results.map slotReply))
  | result => result

def liftResponse : Response → Reply
  | .transaction reply => liftB4Reply (ClockedTransaction.Overlap.Legacy.liftReply reply)
  | .wrongArity control => .dispatch (.error (.rejected (.wrongArity control)))
  | .watchInsideMulti => .watchInsideMulti
  | .nullExec => .nullExec

def liftCall (position : Position) (client occurrence : Nat) (request : Request) :
    Invocation Action :=
  let id := match request with
    | .transaction (.command (id, _)) | .unwatch id => id
    | _ => occurrence
  ⟨id, client, (match request with
    | .transaction (.command (_, handler)) => .transaction (.command (liftHandler handler))
    | .transaction .multi => .transaction .multi
    | .transaction .exec => .transaction .exec
    | .transaction .discard => .transaction .discard
    | .transaction (.rejected reason) => .transaction (.rejected (liftRejection reason))
    | .watch key more => .watch key more
    | .unwatch _ => .unwatch
    | .wrongArity control => .wrongArity control), (position id).1, (position id).2⟩

/-- LPUSH and LPOP are deferred by the clocked effects profile. GET, SET and
DEL are the common legacy data commands. -/
def Supported : SessionTransaction.Watch.QueuedCommand → Prop
  | .transaction (.session (.data (.lpush ..))) | .transaction (.session (.data (.lpop _))) => False
  | _ => True

def SlotAdmitted (s : Server) (client : Nat) (entry : Entry) : Prop :=
  Supported entry.2 ∧
  match entry.2 with
  | .transaction (.session (.data _)) =>
    (s.session.databases (s.session.connections client).db).isSome
  | _ => True

/-- Only slots that will run need a configured selection. Queued SELECT can
change the selection for later slots, so check at each actual execution point. -/
def FIFOAdmitted (client : Nat) (s : Server) : List Entry → Prop
  | [] => True
  | entry :: fifo =>
    SlotAdmitted s client entry ∧ FIFOAdmitted client (s.executeEntry client entry.2).2 fifo

def DispatchAdmitted (s : Server) (client : Nat) :
    SessionTransaction.Watch.DispatchRequest → Prop
  | .command entry => Supported entry.2 ∧
    (s.queues client = .idle → SlotAdmitted s client entry)
  | .exec => match s.queues client, s.watches client with
    | .multi rev false, .listening _ => FIFOAdmitted client s rev.reverse
    | _, _ => True
  | _ => True

def Admitted (limits : Limits) (s : Server) (client : Nat) : Request → Prop
  | .watch key more => ClockedArgv.Fits limits (ListArgv.ascii "WATCH" :: key :: more) ∧
      (s.queues client = .idle → s.watches client ≠ .dirty →
        (s.session.databases (s.session.connections client).db).isSome)
  | .transaction req => DispatchAdmitted s client (SessionTransaction.Watch.liftRequest req)
  | _ => True

end Legacy

end Silmaril.Servers.Redis.ClockedTransaction.Watch
