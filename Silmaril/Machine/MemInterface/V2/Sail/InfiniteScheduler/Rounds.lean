module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Programs

/-! # A concrete periodic schedule of two lock-protected writers -/

@[expose] public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler

noncomputable def releasing : SchedulerRA.Tree PUnit :=
  SSA.Tree.node ⟨.inr .release, (2 : Nat)⟩ fun _ => loop

noncomputable def writing : SchedulerRA.Tree PUnit :=
  SSA.Tree.node ⟨.inl (.inl .write), ((1 : Nat), SSA.Val.num 1)⟩ fun _ => releasing

def actor (r : Nat) : SSA.Thr Nat := if r % 2 = 0 then SSA.Thr.main else .inl 3

def cycle (r phase : Nat) : Tick :=
  let t := SSA.Pool.tid 0 (actor r)
  .effect t <| match phase with
    | 0 => .sync t (.acquire 2)
    | 1 => .mem (.store t 1 [1])
    | _ => .sync t (.release 2)

/-- Alternate critical sections forever. The byte value stays at one while
the RA histories continue to record actual writes. -/
def alternating (n : Nat) : Tick := cycle (n / 3) (n % 3)

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler
