module

public import Silmaril.Servers.ObjectStore.Defs
import Silmaril.Servers.State.Thms
import Silmaril.Proofs.Servers.ObjectStore.Safety

@[expose] public section

/-! # Safety comparison on observable call/return histories -/

namespace Silmaril.Servers.ObjectStore

open State

/-- All strong-model histories linearize to the whole-object register. -/
theorem strong_linearizable (Value : Type) :
    (strong Value).Sat (Linearizable register none) :=
  closed_linearizable register none

/-- Every finite strong-model history is possible in the replicated model, for any number
of replicas, including when calls overlap or remain pending. -/
theorem strong_refines_replicated (Value : Type) (others : Nat) :
    (strong Value).Refines (replicated Value others) :=
  Proofs.Servers.ObjectStore.strong_refines_replicated Value others

theorem stale_replicated_for {Value : Type} (value : Value) :
    (replicated Value 1).Hists (staleHistoryFor value) :=
  Proofs.Servers.ObjectStore.stale_replicated_for value

theorem stale_not_linearizable_for {Value : Type} (value : Value) :
    ¬ Linearizable register none (staleHistoryFor value) :=
  Proofs.Servers.ObjectStore.stale_not_linearizable_for value

/-- Two replicas admit a missing GET after an acknowledged PUT. -/
theorem stale_replicated : (replicated Unit 1).Hists staleHistory :=
  stale_replicated_for ()

/-- The stale history violates real-time order in any legal register explanation. -/
theorem stale_not_linearizable : ¬ Linearizable register (none : Option Unit) staleHistory :=
  stale_not_linearizable_for ()

/-- The replicated model can exhibit behavior excluded by the strong model. -/
theorem stale_not_strong : ¬ (strong Unit).Hists staleHistory :=
  fun h => stale_not_linearizable (strong_linearizable Unit _ h)

end Silmaril.Servers.ObjectStore
