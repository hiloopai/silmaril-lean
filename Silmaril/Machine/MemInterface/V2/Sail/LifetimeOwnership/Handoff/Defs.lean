module

public import Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Fork

/-! # Neel Krishnaswami's typed fork/join program with a framed Sail lifetime -/

@[expose] public section
namespace Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Handoff

open _root_.SSA

noncomputable def initial (g : Heap Nat) : MixedScheduler.Source (Val Nat) :=
  RAModelBridge.start 0 (Std.prog1.den PUnit.unit) g

noncomputable def entry (g : Heap Nat) (h : Alloc.Heap) : Cut (Val Nat) :=
  ⟨MixedScheduler.site (initial g), MixedScheduler.parent, ⟨h.table, ∅⟩⟩

/-- The initial heap is entirely a passive frame. Neither SSA support
freshness nor Sail layout room implies the other. -/
structure Compatible (g : Heap Nat) (h : Alloc.Heap) (a : Nat) : Prop where
  bytes : SchedulerRA.agrees h.bytes g
  valid : h.table.Valid
  fresh : a ∉ Nom.supp (𝔸 := Nat) g
  room : h.table.room ⟨a, 1⟩ 1

/-- All lifetime and data turns use the same generation. Join returns
the child's ownership to the parent. The final turn acknowledges return. -/
def word (c : Cell) (j : Nat) : List Event :=
  [.alloc 0 c 0, .sync 0 (.spawn j), .write j c 1, .sync j .finish, .sync 0 (.join j),
   .read 0 c 1, .free 0 c, .sync 0 .finish]

/-- Every frame byte and live block is unchanged. The spent generation stays spent. -/
def result (h : Alloc.Heap) : Alloc.Heap := ⟨h.bytes, ⟨h.table.live, h.table.next + 1⟩⟩

end Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Handoff
