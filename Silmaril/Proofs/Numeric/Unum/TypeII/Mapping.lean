module

public import Silmaril.Numeric.Unum.TypeII.Defs

public section

namespace Silmaril.Proofs.Numeric.Unum.TypeII

open Silmaril.Numeric.Unum.TypeII

variable {n : Nat}

private theorem cut_val (w : Word n) :
    (cut w).val = if w.val < 2 * quarter n then w.val + 2 * quarter n
      else w.val - 2 * quarter n := by
  unfold cut
  split <;> rfl

private theorem next_val (w : Word n) :
    (next w).val = if w.val + 1 < 4 * quarter n then w.val + 1 else 0 := by
  unfold next
  split <;> rfl

theorem cut_cut (w : Word n) : cut (cut w) = w := by
  apply Fin.ext
  simp only [cut_val]
  split_ifs <;> omega

theorem cut_next (w : Word n) : cut (next w) = next (cut w) := by
  apply Fin.ext
  simp only [cut_val, next_val]
  split_ifs <;> omega

theorem cut_parity (w : Word n) : (cut w).val % 2 = w.val % 2 := by
  rw [cut_val]
  split <;> omega

variable {K : Type*} [LinearOrder K] [Field K] [IsStrictOrderedRing K]
variable (E : Env K n)

omit [IsStrictOrderedRing K] in
private theorem u_ge_one (i : Fin (quarter n / 2)) : 1 ≤ E.u i := by
  let z : Fin (quarter n / 2) := ⟨0, by have := i.isLt; omega⟩
  rw [← E.first z rfl]
  exact E.increasing.monotone (Nat.zero_le _)

omit [IsStrictOrderedRing K] in
private theorem u_gt_one (i : Fin (quarter n / 2)) (hi : 0 < i.val) : 1 < E.u i := by
  let z : Fin (quarter n / 2) := ⟨0, by have := i.isLt; omega⟩
  rw [← E.first z rfl]
  exact E.increasing hi

private theorem u_pos (i : Fin (quarter n / 2)) : 0 < E.u i :=
  zero_lt_one.trans_le (u_ge_one E i)

private theorem magnitude_pos (i : Fin (quarter n)) (hi : i.val ≠ 0) :
    0 < E.magnitude i := by
  rw [Env.magnitude, dite_eq_right hi]
  split
  · exact inv_pos.mpr (u_pos E _)
  · exact u_pos E _

theorem magnitude_strictMono : StrictMono E.magnitude := by
  intro i j hij
  change i.val < j.val at hij
  by_cases hi : i.val = 0
  · rw [Env.magnitude, dite_eq_left hi]
    exact magnitude_pos E j (by omega)
  have hj : j.val ≠ 0 := by omega
  simp only [Env.magnitude, dite_eq_right hi, dite_eq_right hj]
  split <;> split
  · apply (inv_lt_inv₀ (u_pos E _) (u_pos E _)).2
    exact E.increasing (by simp only [Fin.mk_lt_mk]; omega)
  · exact (inv_lt_one_of_one_lt₀ (u_gt_one E _ (by dsimp; omega))).trans_le (u_ge_one E _)
  · omega
  · exact E.increasing (by simp only [Fin.mk_lt_mk]; omega)

omit [IsStrictOrderedRing K] in
theorem magnitude_inv (i j : Fin (quarter n)) (h : i.val + j.val = quarter n) :
    E.magnitude i = (E.magnitude j)⁻¹ := by
  have hq := quarter_one_or_even n
  unfold Env.magnitude
  split_ifs <;> try omega
  · congr 2
    apply Fin.ext
    dsimp
    omega
  · rw [inv_inv]
    congr 1
    apply Fin.ext
    dsimp
    omega
  · rw [E.first _ (by dsimp; omega), E.first _ (by dsimp; omega), inv_one]

omit [IsStrictOrderedRing K] in
theorem knot_neg (i j : Index n) (h : i.val + j.val = 2 * quarter n - 2) :
    E.knot i = -E.knot j := by
  unfold Env.knot
  split_ifs <;> try omega
  · congr 2
    apply Fin.ext
    dsimp
    omega
  · rw [neg_neg]
    congr 1
    apply Fin.ext
    dsimp
    omega
  · have hi : i.val = quarter n - 1 := by omega
    have hj : j.val = quarter n - 1 := by omega
    simp [Env.magnitude, hi, hj]

theorem knot_strictMono : StrictMono E.knot := by
  intro i j hij
  change i.val < j.val at hij
  unfold Env.knot
  split <;> split
  · exact neg_lt_neg (magnitude_strictMono E (by simp only [Fin.mk_lt_mk]; omega))
  · apply lt_of_lt_of_le (neg_neg_of_pos (magnitude_pos E _ (by dsimp; omega)))
    let z : Fin (quarter n) := ⟨0, quarter_pos n⟩
    have hz : E.magnitude z = 0 := by simp [Env.magnitude, z]
    rw [← hz]
    exact (magnitude_strictMono E).monotone (Nat.zero_le _)
  · omega
  · exact magnitude_strictMono E (by simp only [Fin.mk_lt_mk]; omega)

omit [IsStrictOrderedRing K] in
theorem atRank_point (i : Index n) (r : Word n) (h : r.val = 2 * i.val + 2) :
    E.atRank r = .point (E.knot i) := by
  unfold Env.atRank
  split_ifs <;> try omega
  congr 2
  apply Fin.ext
  dsimp
  omega

omit [IsStrictOrderedRing K] in
theorem atRank_between (i j : Index n) (r : Word n)
    (hij : j.val = i.val + 1) (h : r.val = 2 * i.val + 3) :
    E.atRank r = .between (E.knot i) (E.knot j) := by
  unfold Env.atRank
  split_ifs <;> try omega
  congr 2 <;> apply Fin.ext <;> dsimp <;> omega

omit [IsStrictOrderedRing K] in
theorem decode_magnitude (i : Fin (quarter n)) (w : Word n) (h : w.val = 2 * i.val) :
    E.decode w = .point (E.magnitude i) := by
  let j : Index n := ⟨quarter n - 1 + i.val, by omega⟩
  have hr : (cut w).val = 2 * j.val + 2 := by
    rw [cut_val]
    dsimp [j]
    split <;> omega
  rw [Env.decode, atRank_point E j (cut w) hr]
  simp [Env.knot, j]

omit [IsStrictOrderedRing K] in
theorem decode_u (i : Fin (quarter n / 2)) (w : Word n)
    (h : w.val = quarter n + 2 * i.val) : E.decode w = .point (E.u i) := by
  have hq := quarter_one_or_even n
  let j : Fin (quarter n) := ⟨quarter n / 2 + i.val, by omega⟩
  have hj : j.val ≠ 0 := by dsimp [j]; omega
  rw [decode_magnitude E j w (by dsimp [j]; omega), Env.magnitude, dite_eq_right hj]
  simp [j]

theorem inhabited_cell (w : Word n) : ∃ x, (E.decode w).contains x := by
  unfold Env.decode Env.atRank
  split
  · exact ⟨none, trivial⟩
  split
  · obtain ⟨x, hx⟩ := exists_lt (E.knot ⟨0, by have := quarter_pos n; omega⟩)
    exact ⟨some x, hx⟩
  split
  · obtain ⟨x, hx⟩ := exists_gt (E.knot ⟨2 * quarter n - 2, by have := quarter_pos n; omega⟩)
    exact ⟨some x, hx⟩
  split
  · exact ⟨some _, rfl⟩
  · have h := (cut w).isLt
    let i : Index n := ⟨(cut w).val / 2 - 1, by omega⟩
    let j : Index n := ⟨(cut w).val / 2, by omega⟩
    obtain ⟨x, hx⟩ := exists_between (knot_strictMono E (show i < j by simp only [i, j, Fin.mk_lt_mk]; omega))
    exact ⟨some x, hx⟩

private theorem before (r : Word n) (i : Index n) (x : K)
    (hx : (E.atRank r).contains (some x)) (hr : r.val < 2 * i.val + 2) :
    x < E.knot i := by
  unfold Env.atRank at hx
  split at hx
  · exact hx.elim
  split at hx
  · exact lt_of_lt_of_le hx ((knot_strictMono E).monotone (Nat.zero_le _))
  split at hx
  · omega
  split at hx
  · change x = _ at hx
    rw [hx]
    apply knot_strictMono
    change r.val / 2 - 1 < i.val
    omega
  · refine hx.2.trans_le ((knot_strictMono E).monotone ?_)
    change r.val / 2 ≤ i.val
    omega

private theorem after (r : Word n) (i : Index n) (x : K)
    (hx : (E.atRank r).contains (some x)) (hr : 2 * i.val + 2 < r.val) :
    E.knot i < x := by
  unfold Env.atRank at hx
  split at hx
  · omega
  split at hx
  · omega
  split at hx
  · refine lt_of_le_of_lt ((knot_strictMono E).monotone ?_) hx
    change i.val ≤ 2 * quarter n - 2
    omega
  split at hx
  · change x = _ at hx
    rw [hx]
    apply knot_strictMono
    change i.val < r.val / 2 - 1
    omega
  · refine lt_of_le_of_lt ((knot_strictMono E).monotone ?_) hx.1
    change i.val ≤ r.val / 2 - 1
    omega

/-- Separate two occupied ranks by an exact point, possibly at one of them. -/
theorem ordered (r s : Word n) (x y : K)
    (hx : (E.atRank r).contains (some x)) (hy : (E.atRank s).contains (some y))
    (hrs : r.val < s.val) : x < y := by
  have hr : r.val ≠ 0 := by
    intro h
    simp [Env.atRank, h, Cell.contains] at hx
  let i : Index n := ⟨(r.val - 1) / 2, by omega⟩
  have hri : r.val ≤ 2 * i.val + 2 := by dsimp [i]; omega
  have his : 2 * i.val + 2 ≤ s.val := by dsimp [i]; omega
  rcases hri.eq_or_lt with h | h
  · rw [atRank_point E i r h] at hx
    change x = _ at hx
    exact hx.trans_lt (after E s i y hy (by omega))
  have hx' := before E r i x hx h
  rcases his.eq_or_lt with h' | h'
  · rw [atRank_point E i s h'.symm] at hy
    change y = _ at hy
    exact hx'.trans_eq hy.symm
  · exact hx'.trans (after E s i y hy h')

omit [IsStrictOrderedRing K] in
private theorem covers_below (x : K) (k : Nat) (hk : k < 2 * quarter n - 1)
    (hx : x < E.knot ⟨k, hk⟩) : ∃ r, (E.atRank r).contains (some x) := by
  induction k with
  | zero => exact ⟨⟨1, by omega⟩, hx⟩
  | succ k ih =>
    let i : Index n := ⟨k, by omega⟩
    rcases lt_trichotomy x (E.knot i) with h | h | h
    · exact ih i.isLt h
    · let r : Word n := ⟨2 * k + 2, by omega⟩
      refine ⟨r, ?_⟩
      rw [atRank_point E i r rfl]
      exact h
    · let r : Word n := ⟨2 * k + 3, by omega⟩
      refine ⟨r, ?_⟩
      rw [atRank_between E i ⟨k + 1, hk⟩ r rfl rfl]
      exact ⟨h, hx⟩

omit [IsStrictOrderedRing K] in
private theorem covers (x : K) : ∃ r, (E.atRank r).contains (some x) := by
  have hq := quarter_pos n
  let i : Index n := ⟨2 * quarter n - 2, by omega⟩
  rcases lt_trichotomy x (E.knot i) with h | h | h
  · exact covers_below E x i.val i.isLt h
  · let r : Word n := ⟨2 * i.val + 2, by omega⟩
    refine ⟨r, ?_⟩
    rw [atRank_point E i r rfl]
    exact h
  · let r : Word n := ⟨4 * quarter n - 1, by omega⟩
    refine ⟨r, ?_⟩
    have hr : r.val + 1 = 4 * quarter n := by dsimp [r]; omega
    unfold Env.atRank
    split
    · omega
    split
    · omega
    exact h

omit [IsStrictOrderedRing K] in
theorem infinity_iff (w : Word n) :
    (E.decode w).contains none ↔ w.val = 2 * quarter n := by
  have h : (cut w).val = 0 ↔ w.val = 2 * quarter n := by
    rw [cut_val]
    split <;> omega
  rw [← h]
  unfold Env.decode Env.atRank
  split_ifs <;> simp_all [Cell.contains]

omit [IsStrictOrderedRing K] in
theorem point_iff (w : Word n) :
    (∃ x, E.decode w = .point x) ↔ w.val % 2 = 0 ∧ w.val ≠ 2 * quarter n := by
  have hi := infinity_iff E w
  have hp := cut_parity w
  unfold Env.decode Env.atRank at hi ⊢
  split_ifs at hi ⊢ <;> simp [Cell.contains] at hi ⊢ <;> omega

theorem partition (x : Option K) : ∃! w : Word n, (E.decode w).contains x := by
  cases x with
  | none =>
    let w : Word n := ⟨2 * quarter n, by have := quarter_pos n; omega⟩
    exact ⟨w, (infinity_iff E w).2 rfl, fun v hv => Fin.ext ((infinity_iff E v).1 hv)⟩
  | some x =>
    obtain ⟨r, hr⟩ := covers E x
    refine ⟨cut r, by simpa [Env.decode, cut_cut] using hr, fun w hw => ?_⟩
    rcases lt_trichotomy (cut w).val r.val with h | h | h
    · exact (lt_irrefl x (ordered E (cut w) r x x hw hr h)).elim
    · rw [← Fin.ext h, cut_cut]
    · exact (lt_irrefl x (ordered E r (cut w) x x hr hw h)).elim

end Silmaril.Proofs.Numeric.Unum.TypeII
