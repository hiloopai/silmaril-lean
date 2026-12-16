module

public import Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Defs

/-! # FIFO profile with drained lifetime boundaries -/

@[expose] public section
namespace Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership

open Silmaril.X86.MemoryModel.Tso

/-- Between lifetime turns use the existing mixed buffer and synchronization rules.
A lifetime turn requires drained input and immediately commits its backing byte.
This profile does not model concurrent internals of an allocator. -/
def Buffered (s : XState Nat) (e : Event) (v : XState Nat) : Prop :=
  match e with
  | .alloc _ c b => s = xembed s.memory ∧ v = xembed (writeMem s.memory c.addr [b])
  | .free _ c => s = xembed s.memory ∧ v = xembed (writeMem s.memory c.addr [0])
  | _ => MixedScheduler.buffered s e.action v

end Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership
