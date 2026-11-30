module

public import Silmaril.Servers.Redis.History.Defs
import Silmaril.Proofs.Servers.Redis.History

public section

namespace Silmaril.Servers.Redis

/-- Real-time schedules additionally preserve order between nonoverlapping calls. -/
theorem concurrent_le_sc : concurrent ≤ sc :=
  fun _ _ _ ⟨order, ⟨valid, perm, ordered⟩, runEq⟩ =>
    ⟨order, ⟨valid, perm, ordered.imp (fun h hp => h (.inr hp))⟩, runEq⟩

/-- If the chosen enumeration orders every pair by required precedence, the only concurrent
observation is its deterministic run, including original IDs, replies and final store. -/
theorem concurrent_iff_run_of_order {store : Store} {history canonical : History}
    {outcome : Observation} (valid : history.Valid) (perm : canonical.Perm history)
    (forward : canonical.Pairwise Invocation.Precedes) :
    concurrent store history outcome ↔ run store canonical.schedule = outcome :=
  Proofs.Servers.Redis.concurrent_iff_run_of_order valid perm forward

/-- For nonoverlapping completed calls in chronological order, even across different clients,
real-time scheduling reduces to the sequential run. -/
theorem concurrent_iff_run_of_nonoverlap {store : Store} {history canonical : History}
    {outcome : Observation} (valid : history.Valid) (perm : canonical.Perm history)
    (nonoverlap : canonical.Pairwise (fun a b => a.returned < b.invoked)) :
    concurrent store history outcome ↔ run store canonical.schedule = outcome :=
  concurrent_iff_run_of_order valid perm (nonoverlap.imp Or.inl)

/-- A single client in invocation order has a unique SC run, including with pipelining. -/
theorem sc_iff_run_of_one_client {store : Store} {history canonical : History}
    {outcome : Observation} (valid : history.Valid) (perm : canonical.Perm history)
    (invocationOrder : canonical.Pairwise (fun a b => a.invoked < b.invoked))
    {client : Nat} (oneClient : ∀ a ∈ history, a.client = client) :
    sc store history outcome ↔ run store canonical.schedule = outcome :=
  Proofs.Servers.Redis.sc_iff_run_of_one_client valid perm invocationOrder oneClient

/-- The additional real-time constraint leaves that single-client run unchanged. -/
theorem concurrent_iff_run_of_one_client {store : Store} {history canonical : History}
    {outcome : Observation} (valid : history.Valid) (perm : canonical.Perm history)
    (invocationOrder : canonical.Pairwise (fun a b => a.invoked < b.invoked))
    {client : Nat} (oneClient : ∀ a ∈ history, a.client = client) :
    concurrent store history outcome ↔ run store canonical.schedule = outcome :=
  Proofs.Servers.Redis.concurrent_iff_run_of_one_client valid perm invocationOrder oneClient

/-- A completed SET followed by another client's GET returning null has an SC explanation
from an empty store. Every real-time schedule gives the GET the written value. -/
theorem sc_without_real_time :
    ∃ history reply, SequentiallyConsistent Store.empty history reply ∧
      ¬ ∃ outcome, concurrent Store.empty history outcome ∧ MatchesReplies reply outcome.1 :=
  Proofs.Servers.Redis.sc_without_real_time

end Silmaril.Servers.Redis
