module

public import Silmaril.SSA.RangeCSL.Defs

public section

namespace Silmaril.SSA.RangeCSL.Proofs

open _root_.SSA SepAlg

variable {V : Type} {q r : Share} {d s n m x : Nat} {v u : Nat → V}
variable {h f w : Heap V}

theorem slice_empty (q : Share) (d : Nat) (v : Nat → V) : slice q d 0 v = emp := by
  apply Heap.ext
  funext x
  exact ite_eq_right (show ¬ In d 0 x by unfold In; omega)

theorem slice_congr (hv : ∀ x, In d n x → v x = u x) :
    slice q d n v = slice q d n u := by
  apply Heap.ext
  funext x
  by_cases hx : In d n x
  · simp only [slice, ite_eq_left hx, hv x hx]
  · simp only [slice, ite_eq_right hx]

theorem adjacent (q : Share) (d n m : Nat) (v : Nat → V) :
    Join (slice q d n v) (slice q (d+n) m v) (slice q d (n+m) v) := by
  intro x
  simp only [slice, In]
  split <;> split <;> split <;> first | omega | rfl

theorem star_singletons (j : Join h f w) : star {h} {f} = {w} := by
  apply Set.ext
  intro a
  constructor
  · rintro ⟨_, _, rfl, rfl, k⟩
    exact join_func k j
  · rintro rfl
    exact ⟨h, f, rfl, rfl, j⟩

theorem split (q : Share) (d n m : Nat) (v : Nat → V) :
    owns q d (n+m) v = star (owns q d n v) (owns q (d+n) m v) := by
  exact (star_singletons (adjacent q d n m v)).symm

theorem points_eq (q : Share) (d : Nat) (v : Nat → V) (n : Nat) :
    points q d v n = owns q d n v := by
  induction n with
  | zero => simp only [points, owns, slice_empty]
  | succ n ih => rw [points, ih, ← split]

theorem share_split (a b c : Share) (e : c.val = a.val + b.val) (d n : Nat) (v : Nat → V) :
    owns c d n v = star (owns a d n v) (owns b d n v) := by
  symm
  apply star_singletons
  intro x
  by_cases hx : In d n x
  · simp only [slice, ite_eq_left hx]
    exact ⟨rfl, rfl, e, by simp [byte], rfl⟩
  · simp only [slice, ite_eq_right hx]
    rfl

theorem overlap (j : Join (slice q d n v) (slice r s m u) w)
    (hd : In d n x) (hs : In s m x) : v x = u x ∧ q.val + r.val ≤ 1 := by
  have k := j x
  simp only [slice, ite_eq_left hd, ite_eq_left hs] at k
  obtain ⟨c, hc, _⟩ := OJoin.some_some_iff.mp k
  exact ⟨hc.1, hc.2.2.1 ▸ c.le⟩

theorem read_join (j : Join h f w) {a : LCell V} (ha : h.get x = some a) :
    ∃ b, w.get x = some b ∧ b.fml = a.fml := by
  have k := j x
  rw [ha] at k
  cases e : f.get x with
  | none => rw [e] at k; exact ⟨a, k, rfl⟩
  | some c =>
    rw [e] at k
    obtain ⟨b, hb, ew⟩ := OJoin.some_some_iff.mp k
    exact ⟨b, ew, hb.2.1⟩

theorem exclusive (j : Join h f w) {a : V} (ha : h.get x = some (byte whole a)) :
    f.get x = none ∧ w.get x = h.get x := by
  have k := j x
  cases e : f.get x with
  | none => exact ⟨rfl, OJoin.none_right_iff.mp (e ▸ k)⟩
  | some c =>
    rw [ha, e] at k
    obtain ⟨b, hb, _⟩ := OJoin.some_some_iff.mp k
    have eq : b.q = 1 + c.q := hb.2.2.1
    linarith only [eq, b.le, c.pos]

theorem reads_slice (q : Share) (d n : Nat) (v : Nat → V) :
    Reads (slice q d n v) d n := by
  exact fun x hx => ⟨byte q (v x), ite_eq_left hx⟩

theorem writes_slice (d n : Nat) (v : Nat → V) :
    Writes (slice whole d n v) d n := by
  exact fun x hx => ⟨v x, ite_eq_left hx⟩

theorem reads_of_writes (a : Writes h d n) : Reads h d n := by
  intro x hx
  obtain ⟨b, hb⟩ := a x hx
  exact ⟨_, hb⟩

theorem reads_join (j : Join h f w) (a : Reads h d n) : Reads w d n := by
  intro x hx
  obtain ⟨b, hb⟩ := a x hx
  obtain ⟨c, hc, _⟩ := read_join j hb
  exact ⟨c, hc⟩

theorem writes_join (j : Join h f w) (a : Writes h d n) : Writes w d n := by
  intro x hx
  obtain ⟨b, hb⟩ := a x hx
  exact ⟨b, (exclusive j hb).2.trans hb⟩

theorem nonalias (j : Join h f w) (a : Writes h d n) (b : Reads f s m) :
    n = 0 ∨ m = 0 ∨ d+n ≤ s ∨ s+m ≤ d := by
  by_contra e
  obtain ⟨_, ha⟩ := a (max d s) (by unfold In; omega)
  obtain ⟨_, hb⟩ := b (max d s) (by unfold In; omega)
  rw [(exclusive j ha).1] at hb
  cases hb

theorem agrees_part (j : Join h f w) (a : Agrees w v) : Agrees h v := by
  intro x b hb
  obtain ⟨c, hc, eq⟩ := read_join j hb
  exact eq.symm.trans (a x c hc)

theorem patch_frame (j : Join h f w) (a : Writes h d n) (v : Nat → V) :
    Join (patch h d n v) f (patch w d n v) := by
  intro x
  by_cases hx : In d n x
  · obtain ⟨b, hb⟩ := a x hx
    simp only [patch, ite_eq_left hx, (exclusive j hb).1]
    exact OJoin.none_right _
  · simpa only [patch, ite_eq_right hx] using j x

theorem patch_slice (d n : Nat) (v u : Nat → V) :
    patch (slice whole d n v) d n u = slice whole d n u := by
  apply Heap.ext
  funext x
  simp only [patch, slice]
  split <;> rfl

theorem disjoint_slices (sep : n = 0 ∨ m = 0 ∨ d+n ≤ s ∨ s+m ≤ d) :
    ∃ w, Join (slice q d n v) (slice r s m u) w := by
  refine ⟨⟨fun x => if In d n x then some (byte q (v x)) else (slice r s m u).get x⟩, ?_⟩
  intro x
  by_cases hx : In d n x
  · have hy : ¬ In s m x := by unfold In at *; omega
    simp only [slice, ite_eq_left hx, ite_eq_right hy]
    rfl
  · simp only [slice, ite_eq_right hx]
    exact OJoin.none_left _

theorem writes_subrange (a : Writes h d n) (lo : d ≤ s) (hi : s+m ≤ d+n) :
    Writes h s m := by
  exact fun x hx => a x ⟨lo.trans hx.1, hx.2.trans_le hi⟩

theorem reads_subrange (a : Reads h d n) (lo : d ≤ s) (hi : s+m ≤ d+n) :
    Reads h s m := by
  exact fun x hx => a x ⟨lo.trans hx.1, hx.2.trans_le hi⟩

theorem patch_subrange (lo : d ≤ s) (hi : s+m ≤ d+n) (v u : Nat → V) :
    patch (slice whole d n v) s m u =
      slice whole d n (fun x => if In s m x then u x else v x) := by
  apply Heap.ext
  funext x
  simp only [patch, slice]
  by_cases hx : In s m x
  · have hy : In d n x := ⟨lo.trans hx.1, hx.2.trans_le hi⟩
    simp only [ite_eq_left hx, ite_eq_left hy]
  · simp only [ite_eq_right hx]

end Silmaril.SSA.RangeCSL.Proofs
