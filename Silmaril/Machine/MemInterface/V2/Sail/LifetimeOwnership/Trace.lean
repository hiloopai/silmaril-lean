module

public import Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Defs

/-! # Witnesses at each source and allocator cut -/

@[expose] public section
namespace Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership

open MixedScheduler (site Source Both)
variable {X : Type} [SSA.Nom.Nominal Nat X]

/-- The shared nominal namespace binds byte addresses and child IDs. -/
def Event.binder : Event → Option Nat
  | .alloc _ c _ => some c.addr
  | .sync _ (.spawn j) => some j
  | _ => none

/-- Source histories outside the finite reserve admit a timestamp-zero allocation. -/
def FreshClock (c : Source X) : Prop := ∀ x, x ∉ c.known → c.mem.clock.ts x = 0

/-- Inherit all ordinary source turns. For lifetimes exhibit the same
binder, continuation and heap update in both source machines. -/
def Turn (root : Nat) (c : Source X) (e : Event) (B : Finset Nat) (d : Source X) : Prop :=
  match e with
  | .alloc t x b => Issue root (site c) e (site d) ∧ Both root c B d ∧
      B = {x.addr} ∧ d.mem = c.mem.alloc t x.addr (SchedulerRA.value b)
  | .free _ x => Issue root (site c) e (site d) ∧ Both root c B d ∧
      B = ∅ ∧ d.mem = c.mem.free x.addr
  | _ => MixedScheduler.Turn root c e.action B d

/-- Complete word with SSA steps, Sail calls and byte equality at every cut. -/
inductive Path (root : Nat) : Source X → Alloc.Heap → List Event → Finset Nat → Source X → Alloc.Heap → Prop
  | nil {c h} : SchedulerRA.agrees h.bytes c.mem.heap → Path root c h [] ∅ c h
  | cons {c d f h k u e es B D} : SchedulerRA.agrees h.bytes c.mem.heap →
      Turn root c e B d → Calls h e k → Path root d k es D f u → Path root c h (e :: es) (B ∪ D) f u

end Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership
