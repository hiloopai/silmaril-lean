module

public import Silmaril.Wasm.Execution.ForthEngine.Device.Memory.Defs
public import Silmaril.Wasm.Execution.MemRep.Defs
import Silmaril.Wasm.Logic.Memory.Thms

/-! # Zero initialization and separated writes to Forth data space -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Device.Memory.Proofs

theorem fits {n : Nat} {i : Cell} (hi : i.toNat < n) :
    i.toNat * 4 + 4 ≤ pages n * 65536 := by
  unfold pages
  omega

theorem disjoint {i j : Cell} (hne : i ≠ j) :
    i.toNat * 4 + 4 ≤ j.toNat * 4 ∨ j.toNat * 4 + 4 ≤ i.toNat * 4 := by
  have ne : i.toNat ≠ j.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
  omega

private theorem load_zero {a k : Nat} (h : a + 4 ≤ k) :
    Execution.Memory.load (MemRep.zeros k) a 4 = some 0 := by
  have hb : a + 4 ≤ (MemRep.zeros k : ByteArray).size := by
    simpa only [MemRep.zeros_byteArray, ByteArray.size, Array.size_replicate] using h
  have hz : Logic.Core.bytesAt (MemRep.zeros k) ⟨a, 4⟩ = List.replicate 4 0 := by
    simp only [Logic.Core.bytesAt, MemRep.zeros_byteArray, Array.toList_replicate,
      List.drop_replicate, List.take_replicate]
    congr 1
    omega
  rw [Logic.Core.load_eq hb, hz]
  rfl

theorem initial {n : Nat} {mt : MemoryType} (hn : Device.valid n)
    (addr : mt.address = .i32) (hp : mt.limits.min.val = pages n) :
    Rep n ⟨mt, MemRep.zeros (mt.limits.min.val * Execution.Memory.pageSize)⟩ State.zero := by
  rw [hp]
  refine ⟨hn, addr, ?_, ?_⟩
  · simp only [MemRep.zeros_byteArray, ByteArray.size, Array.size_replicate,
      Execution.Memory.pageSize]
  · exact fun hi => load_zero (fits hi)

theorem store {n : Nat} {mi : Core.MemInst} {s : State}
    (h : Rep n mi s) {i : Cell} (hi : i.toNat < n) (v : Cell) :
    ∃ bs, Execution.Memory.store mi.bytes (i.toNat * 4) (count := 4) v = some bs ∧
      Rep n {mi with bytes := bs} (s.put i v) := by
  have hb : i.toNat * 4 + 4 ≤ mi.bytes.size := by rw [h.size]; exact fits hi
  have hw := Logic.Core.store_eq (n := 4) v hb
  refine ⟨_, hw, h.valid, h.mem32, (Logic.Core.size_store hw).trans h.size, ?_⟩
  intro j hj
  by_cases he : j = i
  · subst j
    simpa only [State.put, ↓reduceIte] using Logic.Core.load_store_same hw
  · simp only [State.put, ite_eq_right he]
    rw [Logic.Core.load_store_disjoint hw (disjoint (Ne.symm he)), h.load hj]

end Silmaril.Wasm.Execution.ForthEngine.Device.Memory.Proofs
