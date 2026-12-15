module

public import Silmaril.Wasm.Execution.ForthEngine.Defs

/-! # Page counts for the resident image, independent of the Core store -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Memory

/-- Number of pages needed for a header and `count` complete slots.
To allocate zero-based slot `i`, use `pagesFor (i.toNat + 1)`. -/
def pagesFor (count : Nat) : Nat := count / 4096 + 1

theorem slot_fits (l : Lane) (i : Cell) (pages : Nat) :
    (Loc.slot l i).fits pages ↔ pagesFor (i.toNat + 1) ≤ pages := by
  cases l <;> simp only [Loc.fits, Loc.address, Lane.offset, pagesFor] <;> omega

theorem pagesFor_le (count : Nat) : pagesFor count ≤ 65536 ↔ count ≤ maxSlots.toNat := by
  change count / 4096 + 1 ≤ 65536 ↔ count ≤ 268435455
  omega

theorem pagesFor_mono {n k : Nat} (h : n ≤ k) : pagesFor n ≤ pagesFor k :=
  Nat.add_le_add_right (Nat.div_le_div_right h) 1

theorem fits_mono {loc : Loc} {pages n : Nat} (hf : loc.fits pages) (hp : pages ≤ n) : loc.fits n :=
  Nat.le_trans hf (Nat.mul_le_mul_right _ hp)

end Silmaril.Wasm.Execution.ForthEngine.Memory
