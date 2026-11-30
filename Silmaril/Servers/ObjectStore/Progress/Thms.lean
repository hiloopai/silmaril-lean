module

public import Silmaril.Servers.ObjectStore.Progress.Defs
import Silmaril.Proofs.Servers.ObjectStore.Progress

@[expose] public section

/-! # Conditional convergence of the replicated model -/

namespace Silmaril.Servers.ObjectStore

variable {Value : Type} {others : Nat}

/-- After mutations stop, delivery to each replica suffices for permanent agreement on the last
executed mutation (or initial absence if there was none). A GET executed from then on reads it. -/
theorem ReplicaRun.converges (run : ReplicaRun Value others) (cutoff : Nat)
    (quiet : run.QuiescentFrom cutoff) (delivery : run.RefreshesAfter cutoff) :
    run.ConvergesAfter cutoff :=
  Proofs.Servers.ObjectStore.converges run cutoff quiet delivery

/-- Every GET executed after settling reads the cutoff value, whichever replica serves it. -/
theorem ReplicaRun.ConvergesAfter.get_response {run : ReplicaRun Value others} {cutoff : Nat}
    (h : run.ConvergesAfter cutoff) :
    ∃ settled, cutoff ≤ settled ∧ ∀ n, settled ≤ n → ∀ resp next,
      (replicated Value others).handler (run.conf n).st .get resp next →
        resp = .value (run.conf cutoff).st.latest := by
  obtain ⟨settled, time, agreement⟩ := h
  refine ⟨settled, time, fun n hn _ _ ⟨r, step⟩ => ?_⟩
  exact (congrArg Prod.fst step).symm.trans (congrArg Response.value (agreement n hn r))

/-- Every finite replicated history, including the stale example, extends by refresh alone to a
quiescent, convergent run with no further call or return events. -/
theorem convergent_continuation {history : History Value}
    (admitted : (replicated Value others).Hists history) :
    ∃ run : ReplicaRun Value others, (replicated Value others).Reach (run.conf 0) ∧
      (∀ n, (run.conf n).hist = history) ∧ run.QuiescentFrom 0 ∧
      run.RefreshesAfter 0 ∧ run.ConvergesAfter 0 :=
  Proofs.Servers.ObjectStore.convergent_continuation admitted

end Silmaril.Servers.ObjectStore
