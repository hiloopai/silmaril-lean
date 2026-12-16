module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Plan

/-! # Deriving permissions from a fixed protecting mutex for each byte -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler

open RaceUB

/-- The byte stays in its designated mutex while free. -/
def ownerRights (lock : Nat → Nat) (w : Protocol.World Nat) : Rights := fun x =>
  match w.owner (lock x) with
  | none => .mutex (lock x)
  | some t => .thread t

def protectedBy (lock : Nat → Nat) (w : Protocol.World Nat) : Action Nat → Prop
  | .mem e => ∀ x, Covers e x → w.owner (lock x) = some e.thread
  | .sync .. => True

/-- An inductive check on an ordinary Sail control graph, including its
tentative memory replies. The invariant may restrict the reachable states. -/
structure LockDiscipline {Q : Type} (P : Control.Program (Protocol.extended Nat) Nat Q)
    (lock : Nat → Nat) (inv : Q × Protocol.World Nat → Prop) : Prop where
  preserves : ∀ {q z r}, inv q → (Protocol.schedule P).Tr q z r → inv r
  accesses : ∀ {q t e r}, inv q → (Protocol.schedule P).Tr q (.effect t (.mem e)) r →
    protectedBy lock q.2 (.mem e)

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler
