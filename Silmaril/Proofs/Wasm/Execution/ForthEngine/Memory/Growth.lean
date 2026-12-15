module

public import Silmaril.Wasm.Execution.ForthEngine.Memory.Layout
public import Silmaril.Wasm.Logic.Memory.Thms

/-! # Loads on the two sides of a page boundary -/

namespace Silmaril.Wasm.Execution.ForthEngine.Memory.Proofs

private abbrev zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

private theorem zeroSize (n : Nat) : (zeros n).size = n := Array.size_replicate

private theorem loadZeros {a n : Nat} (h : a + 4 ≤ n) :
    Execution.Memory.load (zeros n) a 4 = some 0 := by
  rw [Logic.Core.load_eq (by rw [zeroSize]; exact h)]
  have hs : Logic.Core.bytesAt (zeros n) ⟨a, 4⟩ = List.replicate 4 0 := by
    simp only [Logic.Core.bytesAt, Array.toList_replicate, List.drop_replicate,
      List.take_replicate, Nat.min_eq_left (show 4 ≤ n - a by omega)]
  rw [hs]
  rfl

private theorem loadLeft (x y : ByteArray) {a : Nat} (h : a + 4 ≤ x.size) :
    Execution.Memory.load (x ++ y) a 4 = Execution.Memory.load x a 4 := by
  have h' : a + 4 ≤ x.size + y.size := by omega
  simp [Execution.Memory.load, Execution.Memory.readBytes, h, h', ByteArray.extract_append,
    Nat.sub_eq_zero_of_le h, Nat.sub_eq_zero_of_le (show a ≤ x.size by omega)]

private theorem loadRight (x : ByteArray) {n a : Nat} (h : x.size ≤ a) (hb : a + 4 ≤ x.size + n) :
    Execution.Memory.load (x ++ zeros n) a 4 = some 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  have hj : j + 4 ≤ n := by omega
  rw [← loadZeros hj]
  simp [Execution.Memory.load, Execution.Memory.readBytes, zeroSize, hj,
    Nat.add_assoc, ByteArray.extract_append_size_add]

private theorem pagesOf {mi : Core.MemInst} {k : Nat} (hs : mi.bytes.size = k * 65536) :
    mi.pages = k := by
  simp [Core.MemInst.pages, Execution.Memory.pageSize, hs]

public theorem initial (mt : MemoryType) (h32 : mt.address = .i32) (k : Nat)
    (hk : 1 ≤ k) (hm : k ≤ 65536) :
    Rep ⟨mt, ByteArray.mk (Array.replicate (k * 65536) 0)⟩ Image.zero := by
  let mi : Core.MemInst := ⟨mt, zeros (k * 65536)⟩
  have hs : mi.bytes.size = k * 65536 := zeroSize _
  have hp := pagesOf hs
  change Rep mi Image.zero
  refine ⟨h32, ?_, ?_, ?_, ?_, fun _ => rfl⟩
  · rw [hp]; exact hs
  · rw [hp]; exact hk
  · rw [hp]; exact hm
  · intro l hl
    rw [hp] at hl
    exact loadZeros hl

variable {mi out : Core.MemInst} {im : Image} {delta : Nat}

private theorem extend (h : Rep mi im) (ht : out.type.address = .i32)
    (hb : out.bytes = mi.bytes ++ zeros (delta * 65536)) (hl : mi.pages + delta ≤ 65536) :
    Rep out im ∧ out.pages = mi.pages + delta := by
  have hs : out.bytes.size = (mi.pages + delta) * 65536 := by
    rw [hb, ByteArray.size_append, zeroSize, h.size, Nat.add_mul]
  have hp := pagesOf hs
  have mono : mi.pages ≤ out.pages := hp.symm ▸ Nat.le_add_right _ _
  refine ⟨⟨ht, ?_, h.positive.trans mono, hp.symm ▸ hl, ?_, ?_⟩, hp⟩
  · rw [hp]; exact hs
  · intro l hf
    rw [hb]
    by_cases old : l.fits mi.pages
    · rw [loadLeft _ _ (by rw [h.size]; exact old), h.load old]
    · rw [h.zero old]
      have := Loc.aligned l
      unfold Loc.fits at hf old
      rw [hp, Nat.add_mul, ← h.size] at hf
      exact loadRight _ (by rw [h.size]; omega) hf
  · intro l hf
    exact h.zero (fun old => hf (fits_mono old mono))

public theorem grow (h : Rep mi im) (hg : mi.grow? delta = some out) :
    Rep out im ∧ out.pages = mi.pages + delta := by
  simp only [Core.MemInst.grow?] at hg
  split at hg
  · rename_i bound
    cases Option.some.inj hg
    refine extend h ?_ ?_ ?_
    · exact h.mem32
    · rfl
    · rw [h.mem32] at bound
      exact bound.1
  · cases hg

end Silmaril.Wasm.Execution.ForthEngine.Memory.Proofs
