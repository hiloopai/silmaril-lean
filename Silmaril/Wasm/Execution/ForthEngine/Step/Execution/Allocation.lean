module

public import Silmaril.Wasm.Execution.ForthEngine.Machine.Spec
public import Silmaril.Wasm.Execution.ForthEngine.Step.Effect

/-! # Matching list-machine allocation decisions to Core page growth -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step

/-- At the current memory, each reachable slot request has a permitted
Core outcome agreeing with the machine's count-based allocation decision. -/
def Allocator (P : Numerics.Profile) (ma : Nat) (mi : Core.MemInst)
    (permit : Nat → Bool) : Prop :=
  ∀ i : Cell, i < maxSlots → ∃ out, Room.Grant P ma mi i out ∧
    out.isSome = Machine.space mi.pages permit (i.toNat + 1)

/-- The deterministic oracle returns true on refusal. Check the declared
maximum as well. Machine.space checks the memory32 address-space limit. -/
def oraclePermit (o : Numerics.GrowKind → Nat → Nat → Nat → Bool)
    (ma : Nat) (mi : Core.MemInst) (delta : Nat) : Bool :=
  !(o .memory ma mi.pages delta ||
    mi.type.limits.max.any (fun m => decide (m.val < mi.pages + delta)))

/-- A commit that needs no new slot never consults the allocation policy. -/
def accepted (pages : Nat) (permit : Nat → Bool) (need : Option Cell) : Bool :=
  need.all (fun i => Machine.space pages permit (i.toNat + 1))

/-- At a commit leaf the allocation decision must select the observed outcome.
Other leaves do not request space through the ordinary command emitter. -/
def Matches (pages : Nat) (permit : Nat → Bool) : Plan → Status → Prop
  | .commit need _, status => status = .ok ↔ accepted pages permit need = true
  | _, _ => True

end Silmaril.Wasm.Execution.ForthEngine.Step
