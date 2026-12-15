module

public import Silmaril.Wasm.Execution.ForthEngine.Memory.Thms
public import Silmaril.Wasm.Execution.Core.GrowImpl
meta import Silmaril.Wasm.Execution.Core.GrowImpl
meta import Silmaril.Wasm.Execution.ForthEngine.Memory.Defs

/-! # Last usable slots and a two-page Core allocation -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Memory.Examples

def mt : MemoryType := ⟨.i32, ⟨1, some 2⟩⟩

def firstPage : Core.MemInst := ⟨mt, ⟨Array.replicate 65536 0⟩⟩

theorem firstPage_rep : Rep firstPage Image.zero :=
  Rep.initial (mt := mt) (k := 1) rfl (by decide) (by decide)

example : pagesFor 4095 = 1 ∧ pagesFor 4096 = 2 := by decide

example : (Loc.slot .ret (maxSlots - 1)).address + 4 = 2 ^ 32 := by decide

example : ¬ (Loc.slot .op maxSlots).fits 65536 := by
  rw [Loc.slot_fits_max_iff]; decide

/-- Overwrite the last cell of page one and then ask Core to grow.
The old cell is retained. The first instruction on page two starts at zero. -/
def crossPage : Option (Nat × Cell × Cell) := do
  let a := (Loc.slot .ret 4094).address
  let b ← Execution.Memory.store firstPage.bytes a (count := 4) 0xdeadbeef
  let next ← ({ firstPage with bytes := b } : Core.MemInst).grow? 1
  return (next.pages, ← Execution.Memory.load next.bytes a 4,
    ← Execution.Memory.load next.bytes (Loc.slot .op 4095).address 4)

#guard crossPage = some (2, 0xdeadbeef, 0)
#guard (Execution.Memory.load firstPage.bytes (Loc.slot .op 4095).address 4).isNone
#guard (Execution.Memory.store firstPage.bytes (Loc.slot .data 4095).address (count := 4) 1).isNone
#guard (firstPage.grow? 2).isNone

end Silmaril.Wasm.Execution.ForthEngine.Memory.Examples
