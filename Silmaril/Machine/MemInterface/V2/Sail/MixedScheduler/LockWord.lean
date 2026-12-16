module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Realize

/-! # Byte observations of Neel Krishnaswami's `Std.prog2`
The cell has address 1. Thread 0 is the parent. -/

@[expose] public section
namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB

def critical (k : Nat) (e : XEvent Nat) : List (Action Nat) :=
  [.sync e.thread (.acquire k), .mem e, .sync e.thread (.release k)]

def sections (k j : Nat) (childFirst : Bool) : List (Action Nat) :=
  let child := critical k (.store j 1 [1])
  if childFirst then child ++ critical k (.load 0 1 [1])
    else critical k (.load 0 1 [0]) ++ child

def word (k j : Nat) (childFirst : Bool) : List (Action Nat) :=
  .sync 0 (.spawn j) :: sections k j childFirst ++ [.sync j .finish, .sync 0 (.join j)]

def parent : Protocol.World Nat := Protocol.initial (· == 0)

def deposit (k : Nat) : Rights := fun _ => .mutex k

def zeroByte : Mem := SchedulerRA.single 1 0

def oneByte : Mem := writeMem zeroByte 1 [1]

noncomputable def lockStart : SSA.RAModelBridge.Config Nat (SSA.Val Nat) :=
  SSA.RAModelBridge.start 0 (SSA.Std.prog2.den PUnit.unit) SSA.Heap.empty

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler
