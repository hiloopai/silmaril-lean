module

public import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Defs

/-! # Mutexes and one-shot thread lifetimes for the Sail scheduler -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Protocol

open Silmaril.X86.MemoryModel.Tso
open Control V2.X86

variable {T Q : Type}

/-- All memory commands and their dependent reply types are unchanged.
A successful protocol command returns unit. -/
abbrev extended (T : Type) : Interface :=
  ⟨x86Interface.Cmd ⊕ Sync T, Sum.elim x86Interface.Reply (fun _ => Unit)⟩

def includeMem (T : Type) : Interface.Hom x86Interface (extended T) :=
  ⟨Sum.inl, fun _ => id⟩

inductive Status where
  | fresh | active | finished | joined
  deriving DecidableEq, Repr

structure World (T : Type) where
  status : T → Status
  owner : Nat → Option T

def initial (starts : T → Bool) : World T :=
  ⟨fun t => if starts t then .active else .fresh, fun _ => none⟩

variable [DecidableEq T]

/-- No transition for occupied locks, non-owner releases, reused thread IDs
or premature joins. A blocked request creates no edge. -/
def next (w : World T) (t : T) (op : Sync T) : Option (World T) :=
  if w.status t ≠ .active then none else
    match op with
    | .acquire k => if w.owner k = none then
        some { w with owner := Function.update w.owner k (some t) } else none
    | .release k => if w.owner k = some t then
        some { w with owner := Function.update w.owner k none } else none
    | .spawn u => if w.status u = .fresh then
        some { w with status := Function.update w.status u .active } else none
    | .finish => some { w with status := Function.update w.status t .finished }
    | .join u => if w.status u = .finished then
        some { w with status := Function.update w.status u .joined } else none

/-- Guess successful memory replies as in `Program.schedule`, but validate
synchronization and lifecycle operations already in the control projection. -/
def offers : Handler (extended T) T (Action T) (World T)
  | t, .inl c, r, .mem e, w, w' =>
    w.status t = .active ∧ w' = w ∧ Observes t c r e
  | t, .inr op, _, a, w, w' => a = .sync t op ∧ next w t op = some w'
  | _, _, _, _, _, _ => False

/-- Private steps also require a live issuer. The environment cannot take
steps. Each successful synchronization is visible in the word. -/
def schedule (P : Program (extended T) T Q) :
    Cslib.LTS (Q × World T) (Tick T (Action T)) where
  Tr x z y := (P.run offers (fun _ _ => False)).Tr x z y ∧
    match z with
    | .silent t => x.2.status t = .active
    | _ => True

/-- Schedule checks the protocol. Synchronization itself leaves the SC bytes unchanged. -/
def step (m : Mem) : Action T → Mem → Prop
  | .mem e, u => SCStep m e u
  | .sync .., u => u = m

def Runs (p : Policy) (P : Program (extended T) T Q) (q q' : Q × World T)
    (m : Mem) (es : List (Action T)) (u : Mem) : Prop :=
  Accepts (schedule P) id p step id q q' m es u

end Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Protocol
