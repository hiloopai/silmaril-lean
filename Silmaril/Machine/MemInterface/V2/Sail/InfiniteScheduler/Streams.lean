module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Syntax

/-! # Machine streams without permission fields or a supplied projection -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB

def Feasible (b : RaceLadder.Model) (u : Mem) (k : Nat → Tick) : Prop :=
  match b with
  | .sc => ∃ s, s 0 = u ∧ Follows Protocol.step k s
  | .ra => ∃ s, s 0 = Protocol.RAState.embed (RA.initial u) ∧ Follows Protocol.RAStep k s
  | .tso => ∃ s, s 0 = xembed u ∧ Follows MixedScheduler.buffered k s

variable {X : Type} [SSA.Nom.Nominal Nat X]

def RawRuns (b : RaceLadder.Model) (root : Nat) (q : Nat → RawState X) (k : Nat → Tick) (u : Mem) :=
  (∀ n, (Protocol.schedule (raw root)).Tr (q n) (k n) (q (n + 1))) ∧ Feasible b u k

/-- A source with pure divergence in its only slot. -/
noncomputable def bottomStart : MixedScheduler.Source PUnit :=
  ⟨SSA.St.init ⊥, SSA.RAModelBridge.Memory.initial SSA.Heap.empty, {0}⟩

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler
