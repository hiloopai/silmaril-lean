module

public import Silmaril.Wasm.Execution.ForthEngine.Device.Memory.Defs
public import Silmaril.Wasm.Execution.MemRep.Defs
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Device.Memory.Correct

/-! # Checked cell addressing and representation across writes -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Device.Memory

theorem pages_le {n : Nat} (hn : Device.valid n) : pages n ≤ 65536 := by
  unfold valid at hn
  unfold pages
  omega

/-- Lowering the logical capacity to the unsigned comparison operand is exact. -/
theorem capacity_toNat {n : Nat} (hn : Device.valid n) : (BitVec.ofNat 32 n).toNat = n := by
  unfold valid at hn
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- The unsigned index check precedes the i32 multiply. No accepted index wraps. -/
theorem addr_toNat {n : Nat} {i : Cell} (hn : Device.valid n) (hi : i.toNat < n) :
    (i * 4#32).toNat = i.toNat * 4 := by
  unfold valid at hn
  rw [BitVec.toNat_mul, show (4#32).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]

theorem aligned (i : Cell) : i.toNat * 4 % 4 = 0 := by omega

theorem fits {n : Nat} {i : Cell} (hi : i.toNat < n) :
    i.toNat * 4 + 4 ≤ pages n * 65536 := Proofs.fits hi

theorem disjoint {i j : Cell} (hne : i ≠ j) :
    i.toNat * 4 + 4 ≤ j.toNat * 4 ∨ j.toNat * 4 + 4 ≤ i.toNat * 4 :=
  Proofs.disjoint hne

/-- Core's fresh allocation represents a zero-initialized data space. -/
theorem Rep.initial {n : Nat} {mt : MemoryType} (hn : Device.valid n)
    (addr : mt.address = .i32) (hp : mt.limits.min.val = pages n) :
    Rep n ⟨mt, MemRep.zeros (mt.limits.min.val * Execution.Memory.pageSize)⟩ State.zero :=
  Proofs.initial hn addr hp

/-- The write succeeds, preserves all other cells, and reestablishes the
representation needed for the next invocation. -/
theorem Rep.store {n : Nat} {mi : Core.MemInst} {s : State}
    (h : Rep n mi s) {i : Cell} (hi : i.toNat < n) (v : Cell) :
    ∃ bs, Execution.Memory.store mi.bytes (i.toNat * 4) (count := 4) v = some bs ∧
      Rep n {mi with bytes := bs} (s.put i v) :=
  Proofs.store h hi v

/-! Page rounding and the last addressable cell. The next index would alias
cell zero if a provider checked only the multiplied byte address. -/

example : pages 0 = 0 ∧ pages 16384 = 1 ∧ pages 16385 = 2 ∧ pages (2^30) = 65536 := by
  decide

example : 0x3fffffff#32 * 4#32 = 0xfffffffc#32 ∧ 0x40000000#32 * 4#32 = 0 := by
  decide

example (s : State) (v : Cell) : step (2^30) s (.store v 0x40000000) = (s, none) := rfl

end Silmaril.Wasm.Execution.ForthEngine.Device.Memory
