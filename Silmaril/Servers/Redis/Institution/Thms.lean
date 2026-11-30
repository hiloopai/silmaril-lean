module

public import Silmaril.Servers.Redis.Institution.Defs
public import Silmaril.Servers.Redis.History.Thms
public import Silmaril.Servers.State.Traces.Thms
import Silmaril.Proofs.Servers.Redis.Institution

public section

namespace Silmaril.Servers.Redis

/-- The machine's sequential histories are exactly the command/reply logs computed by `run`,
with the same ending store. The machine forgets occurrence IDs, which the run retains. -/
theorem machine_run_iff (initial : Store) (log : List (State.Op Command Reply)) (final : Store) :
    machine.Run initial (State.opsHistory log) final ↔
      run initial (log.map fun o => (o.id, o.req)) = (log, final) :=
  Proofs.Servers.Redis.machine_run_iff initial log final

/-- For completed sequential use with fresh IDs, model membership checks every reply in
the identified log against the deterministic run from the given initial store. -/
theorem model_logTrace_iff (initial : Store) (log : List (State.Op Command Reply))
    (unique : (log.map State.Op.id).Nodup) :
    (model initial).Tr (logTrace log) ↔
      ∃ final, run initial (log.map fun o => (o.id, o.req)) = (log, final) :=
  Proofs.Servers.Redis.model_logTrace_iff initial log unique

/-- The state-history projection preserves the real-time edges of valid completed histories. -/
theorem retBeforeCall_iff {history : History} {reply : Nat → Reply}
    (valid : history.Valid) {first second : Nat} :
    State.RetBeforeCall (history.toStateHist reply) first second ↔
      ∃ a ∈ history, ∃ b ∈ history, a.id = first ∧ b.id = second ∧ a.returned < b.invoked :=
  Proofs.Servers.Redis.retBeforeCall_iff valid

/-- The same Redis log explains the projected history in the existing real-time-only
specification. Redis additionally orders overlapping invocations on the same client. -/
theorem concurrent_state_linearizable {initial : Store} {history : History}
    {outcome : Observation} {reply : Nat → Reply}
    (h : concurrent initial history outcome) (observed : MatchesReplies reply outcome.1) :
    State.Linearizable atomic initial (history.toStateHist reply) :=
  Proofs.Servers.Redis.concurrent_state_linearizable h observed

/-- SC explains the projected state history by a legal execution. The projection has no
client identities, so the explanation in the state vocabulary only asserts serializability. -/
theorem sc_state_serializable {initial : Store} {history : History}
    {reply : Nat → Reply} (h : SequentiallyConsistent initial history reply) :
    State.Serializable atomic initial (history.toStateHist reply) :=
  Proofs.Servers.Redis.sc_state_serializable h

/-- A pipelined SET and GET on one client can be explained in reverse order by
`State.Linearizable`. Redis's program-order requirement rules out that explanation. -/
theorem state_linearizable_without_client_order :
    ∃ history reply, State.Linearizable atomic Store.empty (history.toStateHist reply) ∧
      ¬ SequentiallyConsistent Store.empty history reply :=
  Proofs.Servers.Redis.state_linearizable_without_client_order

/-- The generic closed host satisfies the server institution's real-time sentence. -/
theorem room_sat_lin (initial : Store) :
    room.Sat (model initial) (Sen.lin (machine.Hist initial)) :=
  (State.Abstraction.closed atomic initial).model_sat_lin

end Silmaril.Servers.Redis
