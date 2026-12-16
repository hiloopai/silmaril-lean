module

public import Silmaril.Wasm.Execution.ForspEngine.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Thms
import Silmaril.Proofs.Wasm.Execution.ForspEngine.Layout

/-! # Addresses and valid extents in a resident Forsp heap -/

public section
namespace Silmaril.Wasm.Execution.ForspEngine

variable {b : Bounds} {im : Image} {pages n : Nat} {h : Handle}

theorem Bounds.growing_valid : Bounds.growing.valid := by decide

theorem Bounds.limit_eq (hb : b.valid) : b.limit.toNat = 32 + 2 * b.nodes.toNat :=
  Proofs.limit_eq hb

theorem Bounds.limit_le (hb : b.valid) : b.limit ≤ ForthEngine.maxSlots := by
  have hn : b.nodes.toNat ≤ 134217711 := hb.1
  change b.limit.toNat ≤ 268435455
  rw [Bounds.limit_eq hb]; omega

theorem Reg.index_lt (r : Reg) : r.index < base := by cases r <;> decide

theorem Live.zero (b : Bounds) (hp : 0 < pages) : Live b ForthEngine.Image.zero pages :=
  Proofs.live_zero b hp

theorem Live.mono (hl : Live b im pages) (hn : pages ≤ n) : Live b im n := by
  have m := Nat.mul_le_mul_right 4096 hn
  exact ⟨Nat.lt_of_lt_of_le hl.heap m, Nat.lt_of_lt_of_le hl.data m,
    Nat.lt_of_lt_of_le hl.returns m, hl.heapLimit, hl.stackLimit, hl.frameLimit, hl.even⟩

theorem Live.reg_fits (hl : Live b im pages) (r : Reg) : r.loc.fits pages := by
  have size := hl.heap
  have idx : r.index.toNat < 32 := r.index_lt
  rw [Reg.loc, ForthEngine.Loc.slot_fits_iff]; omega

/-- Both slots of a published aligned node are readable, including the sentinel. -/
theorem Live.node_fits (hl : Live b im pages) (inHeap : h < im (.hdr .len))
    (even : h.toNat % 2 = 0) (f : Field) : (f.loc h).fits pages :=
  Proofs.node_fits hl inHeap even f

example : ¬ (Bounds.mk 0x08000000 0 0).valid := by decide
example : Node.equal ⟨3, 32, 0, 1⟩ ⟨3, 64, 0, 1⟩ = true := by decide
example : Node.equal ⟨3, 32, 0, 1⟩ ⟨4, 32, 0, 1⟩ = false := by decide

end Silmaril.Wasm.Execution.ForspEngine
