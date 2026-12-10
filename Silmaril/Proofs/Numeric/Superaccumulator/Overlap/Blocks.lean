module

public import Silmaril.Numeric.Superaccumulator.Overlap.Defs
import Silmaril.Proofs.Numeric.Superaccumulator.Overlap.Split
import Silmaril.Proofs.Numeric.Superaccumulator.Overlap.Chunks

public section

namespace Silmaril.Proofs.Numeric.Superaccumulator.Overlap

open Silmaril.Numeric.Superaccumulator.Overlap

theorem capacity_bound : (capacity : Int) * maxTerm < radix ^ width := by decide +kernel

private theorem in_range {v : Int} {n : Nat}
    (hn : n ≤ capacity) (hv : within v (n * maxTerm)) :
    -(radix ^ width) ≤ v ∧ v < radix ^ width := by
  have h := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hn)
    (show 0 ≤ maxTerm by decide +kernel)
  have h' := capacity_bound
  unfold within at hv
  omega

theorem empty_valid : Valid empty := by
  refine ⟨by simp [empty], Nat.zero_le _, Nat.zero_le _, ?_, ?_⟩
  · simp [bounded, empty, within, room, radix]
  · have h : value empty.chunks = 0 := by decide +kernel
    rw [h]
    simp [empty, within]

theorem valid_safe {b : Block} (hb : Valid b) :
    (∀ c ∈ b.chunks, fits64 c) ∧ sweepSafe b.chunks 0 := by
  refine ⟨?_, sweep_safe hb.pending hb.digits (by unfold within; omega)⟩
  intro c hc
  simpa using (carry_step (k := 0) hb.pending (hb.digits c hc) (by unfold within; omega)).2.1

private theorem swept {cs : List Int} {n : Nat} (hw : cs.length = width)
    (hn : n ≤ capacity) (hv : within (value cs) (n * maxTerm)) :
    Valid ⟨sweep cs 0, n, 0⟩ ∧ normal (sweep cs 0) ∧ value (sweep cs 0) = value cs := by
  have ne : cs ≠ [] := by intro he; simp [he, width] at hw
  have val := sweep_value cs 0 ne
  rw [Int.add_zero] at val
  obtain ⟨lo, hi⟩ := in_range hn hv
  have norm := sweep_normal cs 0 (by simpa [hw] using lo) (by simpa [hw] using hi)
  refine ⟨⟨(sweep_length cs 0).trans hw, hn, Nat.zero_le _, ?_, ?_⟩, norm, val⟩
  · simpa [room] using normal_bounded norm
  · simpa [val] using hv

theorem normalize_spec {b : Block} (hb : Valid b) :
    Valid (normalize b) ∧ normal (normalize b).chunks ∧
    value (normalize b).chunks = value b.chunks :=
  swept hb.length hb.total hb.magnitude

private theorem prepare_spec {b : Block} (hb : Valid b) :
    Valid (prepare b) ∧ (prepare b).pending < budget ∧
    value (prepare b).chunks = value b.chunks := by
  unfold prepare
  split
  · exact ⟨(normalize_spec hb).1, by simp [normalize, budget], (normalize_spec hb).2.2⟩
  · exact ⟨hb, by have := hb.pending; omega, rfl⟩

private theorem within_add {a b u v : Int} (ha : within a u) (hb : within b v) :
    within (a + b) (u + v) := by
  unfold within at *
  omega

theorem push_spec {b : Block} (hb : Valid b) (hc : b.count < capacity) (x : Finite64) :
    Valid (push b x) ∧ value (push b x).chunks = value b.chunks + x.units := by
  obtain ⟨ha, hp, hv⟩ := prepare_spec hb
  have hi : x.index + 1 < (prepare b).chunks.length := by
    rw [ha.length]
    have := (split_bounds x).1
    unfold width
    omega
  have val : value (push b x).chunks = value b.chunks + x.units := by
    simp only [push, deposit_value _ _ _ _ hi, split_exact, hv]
  refine ⟨⟨(deposit_length _ _ _ _).trans ha.length, hc, hp, ?_, ?_⟩, val⟩
  · obtain ⟨hl, hh⟩ := deltas x
    have hl' : within x.low (2 ^ 52 - 1) := by unfold within radix at *; omega
    have hr : room ((prepare b).pending + 1) = room (prepare b).pending + (2 ^ 52 - 1) := by
      unfold room
      omega
    simp only [push, hr]
    exact deposit_bounded _ ha.digits hl' hh
  · rw [val]
    simpa [push, Int.add_mul] using within_add hb.magnitude (term_bound x)

private theorem zip_spec {xs ys : List Int} (hl : xs.length = ys.length)
    (hx : bounded xs radix) (hy : bounded ys radix) :
    bounded (xs.zipWith (· + ·) ys) (radix + radix) ∧
    value (xs.zipWith (· + ·) ys) = value xs + value ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [bounded, value]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      obtain ⟨ht, hv⟩ := ih (ys := ys) (by simpa using hl)
        (fun c hc => hx c (by simp [hc])) (fun c hc => hy c (by simp [hc]))
      constructor
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact within_add (hx x (by simp)) (hy y (by simp))
        · exact ht c hc
      · simp only [List.zipWith_cons_cons, value, hv]
        unfold radix
        omega

theorem combined_spec {a b : Block} (ha : Valid a) (hb : Valid b) :
    (combined a b).length = width ∧ bounded (combined a b) (radix + radix) ∧
    sweepSafe (combined a b) 0 ∧ value (combined a b) = value a.chunks + value b.chunks := by
  obtain ⟨va, na, ea⟩ := normalize_spec ha
  obtain ⟨vb, nb, eb⟩ := normalize_spec hb
  obtain ⟨hc, hv⟩ := zip_spec (va.length.trans vb.length.symm)
    (normal_bounded na) (normal_bounded nb)
  have hr : bounded (combined a b) (room 1) := by
    intro c hm
    have := hc c hm
    unfold room radix within at *
    omega
  exact ⟨by simp [combined, va.length, vb.length], hc,
    sweep_safe (by decide) hr (by unfold within; omega), by simpa [combined, ea, eb] using hv⟩

theorem merge_spec {a b : Block} (ha : Valid a) (hb : Valid b)
    (hc : a.count + b.count ≤ capacity) :
    ∃ c, merge? a b = some c ∧ Valid c ∧ c.count = a.count + b.count ∧
      c.pending = 0 ∧ normal c.chunks ∧ value c.chunks = value a.chunks + value b.chunks := by
  obtain ⟨hw, _, _, hv⟩ := combined_spec ha hb
  have hm : within (value (combined a b)) ((↑(a.count + b.count) : Int) * maxTerm) := by
    rw [hv, Int.natCast_add, Int.add_mul]
    exact within_add ha.magnitude hb.magnitude
  obtain ⟨v, n, e⟩ := swept hw hc hm
  exact ⟨_, ite_eq_left hc, v, rfl, rfl, n, e.trans hv⟩

end Silmaril.Proofs.Numeric.Superaccumulator.Overlap
