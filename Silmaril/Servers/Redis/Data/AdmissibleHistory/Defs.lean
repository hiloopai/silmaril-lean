module

public import Silmaril.Servers.Redis.Trace.Defs
public import Silmaril.Servers.Redis.Data.Hash.Counted.Defs
public import Silmaril.Servers.Redis.Data.Legacy.Defs
public import Silmaril.Servers.Redis.Data.Sets.Defs
public import Silmaril.Servers.State.Traces.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Data.AdmissibleHistory

open Silmaril.Relational

/-- The typed families sharing the standalone data store, including the composition in #6056. -/
abbrev Request := Sum Hash.Counted.Request Sets.Command

def atomic (limits : Limits) : State.Atomic Store Request Response :=
  Sequential.sumAtomic (Hash.Counted.atomicWithCounted limits) Sets.atomic

abbrev Outcome (Req Resp : Type) := List (State.Op Req Resp) × Store

/-- Each call is completed and carries a recorded reply indexed by its occurrence ID.
Only replies at IDs in the finite list of calls are observed. -/
structure Completed (Req Resp : Type) where
  calls : Redis.History Req
  reply : Nat → Resp

/-- The identified serial log with the history's concrete replies, including reply order
inside arrays. -/
def serialLog {Req Resp : Type} (reply : Nat → Resp) (order : Redis.History Req) :
    List (State.Op Req Resp) :=
  order.map fun call => ⟨call.id, call.command, reply call.id⟩

/-- The server-core trace of a serial log. As in the State bridge, the core identity has one
connection per occurrence. Client program order is checked on the completed calls. -/
def serialTrace {Req Resp : Type} (log : List (State.Op Req Resp)) :
    Servers.Trace (State.sig Req Resp) :=
  Servers.Trace.seq (log.map fun op => (⟨op.id, 0⟩, op.req, op.resp))

/-- A legal log that uses all completed calls in client program order and agrees with each
recorded response. Outcomes form the pointwise lattice of query relations. -/
def admissible {Req Resp : Type} (handler : State.Atomic Store Req Resp) :
    QueryRel Store (Completed Req Resp) (Outcome Req Resp) :=
  fun initial history (log, final) => ∃ order, SCOrder history.calls order ∧
    log.map (fun op => (op.id, op.req)) = order.schedule ∧
    MatchesReplies history.reply log ∧ State.Legal handler initial log final

/-- Decode the schedule and replay the concrete responses with the relational server machine.
The machine chooses intermediate stores subject to its handler relation. The final store
is part of the outcome. -/
def replay {Req Resp : Type} (handler : State.Atomic Store Req Resp) :
    QueryRel Store (Completed Req Resp × List Nat) (Outcome Req Resp) :=
  fun initial (history, choices) (log, final) => ∃ order,
    Redis.Trace.scSchedule? history.calls choices = some order ∧
    serialLog history.reply order = log ∧
    handler.machine.Run initial (State.opsHistory log) final

/-- Project replay outcomes to serial call/return traces and the entire final store. -/
def project {Req Resp : Type} (handler : State.Atomic Store Req Resp) :
    QueryRel Store (Completed Req Resp × List Nat) (Servers.Trace (State.sig Req Resp) × Store) :=
  (replay handler).observe fun (log, final) => (serialTrace log, final)

/-- The old deterministic core commands use the typed foundation injection. -/
def embedLegacyCommand (command : Redis.Command) : Sequential.Request :=
  Sequential.ofData (Legacy.embedCommand command)

def embedLegacy (history : Redis.History) (reply : Nat → Redis.Reply) :
    Completed Sequential.Request Response :=
  ⟨history.map (Invocation.map embedLegacyCommand), Legacy.embedReply ∘ reply⟩

/-- Embed the whole observation, including its final store. -/
def embedLegacyObservation (outcome : Redis.Observation) :
    Sequential.Observation Sequential.Request :=
  Sequential.mapObservation Sequential.ofData (Legacy.embedObservation outcome)

end Silmaril.Servers.Redis.Data.AdmissibleHistory

end
