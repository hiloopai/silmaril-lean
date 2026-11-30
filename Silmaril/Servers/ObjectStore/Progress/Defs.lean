module

public import Silmaril.Servers.ObjectStore.Defs

@[expose] public section

/-! # Progress assumptions for replica convergence -/

namespace Silmaril.Servers.ObjectStore

open State

variable {Value : Type} {others : Nat}

/-- A continuation of the replicated host from any configuration. For a continuation of an
observed history, take its first configuration from a reachability witness for that history. -/
structure ReplicaRun (Value : Type) (others : Nat) where
  conf : Nat → Conf (ReplicaState Value others) (Request Value) (Response Value)
  step : ∀ n, Step (replicated Value others).handler (replicated Value others).env
    (conf n) (conf (n + 1))

/-- From `cutoff` onward, any execution appended to the host log is a GET. In particular,
a PUT or DELETE that was pending at the cutoff cannot execute later. -/
def ReplicaRun.QuiescentFrom (run : ReplicaRun Value others) (cutoff : Nat) : Prop :=
  ∀ n, cutoff ≤ n → ∀ op,
    (run.conf (n + 1)).log = (run.conf n).log ++ [op] → op.req = .get

/-- Each replica takes a refresh step at some time at or after the cutoff. A refresh of an
already up-to-date replica may be a stutter, as the host records no internal step labels. -/
def ReplicaRun.RefreshesAfter (run : ReplicaRun Value others) (cutoff : Nat) : Prop :=
  ∀ r, ∃ n, cutoff ≤ n ∧
    run.conf (n + 1) = { run.conf n with st := (run.conf n).st.refresh r }

/-- From some time at or after the cutoff, every replica displays the cutoff's authoritative value. -/
def ReplicaRun.ConvergesAfter (run : ReplicaRun Value others) (cutoff : Nat) : Prop :=
  ∃ settled, cutoff ≤ settled ∧ ∀ n, settled ≤ n → ∀ r,
    (run.conf n).st.copies r = (run.conf cutoff).st.latest

end Silmaril.Servers.ObjectStore
