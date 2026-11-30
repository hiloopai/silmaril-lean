module

public import Silmaril.Servers.Redis.Defs

@[expose] public section

namespace Silmaril.Servers.Redis

variable {Req Req' Resp : Type}

/-- The identified commands of a candidate server order. -/
def History.schedule (order : History Req) : List (Nat × Req) :=
  order.map fun request => (request.id, request.command)

/-- Translate a command while preserving the identity, client and event positions. -/
def Invocation.map (f : Req → Req') (call : Invocation Req) : Invocation Req' :=
  ⟨call.id, call.client, f call.command, call.invoked, call.returned⟩

/-- Program order is invocation order on the same client, including pipelined calls. -/
def Invocation.ClientBefore (first second : Invocation Req) : Prop :=
  first.client = second.client ∧ first.invoked < second.invoked

/-- An SC order uses each completed occurrence once and preserves its client's program order.
Event positions validate the input and specify program order within a client. Across clients,
the order puts no constraint on when a completed operation took effect. -/
def SCOrder (history order : History Req) : Prop :=
  history.Valid ∧ order.Perm history ∧
    order.Pairwise (fun first second => ¬ second.ClientBefore first)

/-- Observations of the deterministic single server under SC scheduling. This relation
specifies orders of completed commands in this model, with no replication semantics. -/
def sc : Outcomes History Observation :=
  fun store history outcome => ∃ order, SCOrder history order ∧
    run store order.schedule = outcome

/-- Agreement with recorded responses on every issued identity. Values at unused IDs are ignored. -/
def MatchesReplies (reply : Nat → Resp) (log : List (State.Op Req Resp)) : Prop :=
  ∀ op ∈ log, op.resp = reply op.id

/-- A completed history with recorded replies has a legal explanation in program order. -/
def SequentiallyConsistent (store : Store) (history : History) (reply : Nat → Reply) : Prop :=
  ∃ outcome, sc store history outcome ∧ MatchesReplies reply outcome.1

end Silmaril.Servers.Redis

end
