module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler.Turns

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVScheduler.Bytes

/-! # Successful scheduler turns and erased bytes -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB InfiniteScheduler
open SchedulerRA (value agrees)
variable {X : Type} [SSA.Nom.Nominal Nat X] {root lock : Nat}
  {c d : Config X} {z : Tick} {u v : Mem}

/-- Forgetting the label yields one actual scheduler step without a fresh binder. -/
theorem turn_step (h : Turn root c z d) :
    SSA.RAV.RPoolStep (SSA.RAV.mach Nat) c.control c.mem ∅ d.control d.mem :=
  Proofs.turn_step h

theorem store_agrees {w : SSA.Heap Nat} (h : agrees u w) (a : Nat) (b : Byte) :
    agrees (writeMem u a [b]) (w.set a (value b)) :=
  Proofs.store_agrees h a b

variable {m : SSA.RAV.Mem Nat} {V : SSA.RA.View Nat} {a : Nat} {b : Byte}

/-- A current read leaves both the view and history unchanged. -/
theorem read_now (cur : SSA.RAV.Cur V m) (eq : (SSA.RAV.erase m).val a = some (value b)) :
    SSA.RAF.CompactStep m V (.read a (value b)) m V :=
  Proofs.read_now cur eq

/-- Any time strictly above the current view is legal. -/
theorem write_later (cur : SSA.RAV.Cur V m) (mapped : a ∈ m.dom)
    (t : Nat) (ht : 0 < t) (later : V.ts a < t) :
    SSA.RAF.CompactStep m V (.write a (value b)) (SSA.RAV.wr m a t ht (value b) V) (V.set a t) :=
  Proofs.write_later cur mapped t ht later

/-- Every successful labelled RAV turn projects to SC, even without currency. -/
theorem erase_turn (h : Turn root c z d) (before : agrees u (SSA.RAV.erase c.mem))
    (after : agrees v (SSA.RAV.erase d.mem)) :
    lift Protocol.step u z v :=
  Proofs.erase_turn h before after

end Silmaril.Machine.MemInterface.V2.Sail.RAVScheduler
