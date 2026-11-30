module

public import Silmaril.Servers.Redis.History.Defs
public import Silmaril.Servers.State.Traces.Defs

@[expose] public section

namespace Silmaril.Servers.Redis

/-- Redis's typed command/reply interface in the server institution. -/
abbrev signature : Servers.Sig := State.sig Command Reply

abbrev room := Servers.room signature

abbrev machine : Machine signature Store := atomic.machine

/-- One server with a persistent store and no environment writes. The host includes pending
calls and allows arbitrary scheduling of arrived requests. -/
def model (initial : Store) : Model signature :=
  (State.Server.closed atomic initial).model

/-- Project an identified sequential log to the server trace of its completed exchanges.
The state-history adapter uses connection `id`, position zero, for each occurrence. -/
def logTrace (log : List (State.Op Command Reply)) : Trace signature :=
  Trace.seq (log.map fun op => (⟨op.id, 0⟩, op.req, op.resp))

/-- Attach both endpoints of each completed occurrence and sort them in observed event order. -/
def History.timeline (history : History) (reply : Nat → Reply) :
    List (Nat × State.Ev Command Reply) :=
  (history.flatMap fun a => [(a.invoked, .call a.id a.command), (a.returned, .ret a.id (reply a.id))])
    |>.mergeSort (fun a b => a.1 ≤ b.1)

/-- The real-time history seen by the state-server specification. It keeps IDs and replies
and forgets clients. The core's `Sen.sc` preserves all events on each connection.
Here `State.toTrace` assigns one connection per occurrence, so program order still
belongs to the Redis history. -/
def History.toStateHist (history : History) (reply : Nat → Reply) : State.Hist Command Reply :=
  (history.timeline reply).map Prod.snd

end Silmaril.Servers.Redis

end
