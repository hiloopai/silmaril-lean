module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Defs

/-! # Linking consecutive ticks to the two SSA machines -/

@[expose] public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler

open MixedScheduler (Site site State Source Local Both Turn)
open Silmaril.X86.MemoryModel.Tso RaceUB
variable {X : Type} [SSA.Nom.Nominal Nat X]

def Link (root : Nat) (c : Source X) (z : Tick) (B : Finset Nat) (d : Source X) : Prop :=
  match z with
  | .effect _ a => Turn root c a B d
  | .silent t => Local root (site c) t (site d) ∧ Both root c B d
  | .env => False

def Linked (root : Nat) (q : Nat → State X) (k : Nat → Tick) (m : Nat → Mem)
    (c : Nat → Source X) (B : Nat → Finset Nat) :=
  ∀ n, site (c n) = (q n).1.1 ∧ SchedulerRA.agrees (m n) (c n).mem.heap ∧
    Link root (c n) (k n) (B n) (c (n + 1))

def Mapped (w : SSA.Heap Nat) (k : Nat → Tick) :=
  ∀ n t e, k n = .effect t (.mem e) → SchedulerRA.mapped w e

/-- Names bound up to a finite cut. No infinite nominal binder is assumed. -/
def names (B : Nat → Finset Nat) : Nat → Finset Nat
  | 0 => ∅
  | n + 1 => names B n ∪ B n

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler
