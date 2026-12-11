module

public import Silmaril.X86.Intrinsics.Special.Defs
import Silmaril.Numeric.Ieee754.Std.CoreBridge

public section

namespace Silmaril.Proofs.X86.Intrinsics.Special

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std

private theorem rep_pow (g : Grid) (hp : 1 ≤ g.prec) (e : ℤ) (h : g.Admits e) :
    g.Rep ((2 : ℚ)^e) := by
  simpa using g.rep_mul (K := ℚ) hp (k := 1) (by exact Nat.one_le_pow _ _ (by decide)) h

private theorem lower (g : Grid) (hp : 1 ≤ g.prec) (mode : RoundingMode) (s : Bool)
    {r x : ℚ} (hr : g.Rep r) (hx : r ≤ x) : r ≤ g.roundMagQ mode s x := by
  obtain ⟨d, u, hd, hu, h | h⟩ :=
    (g.roundMagQ_spec hp mode s ((Grid.rep_nonneg hr).trans hx)).bounds
  · exact h ▸ hd.2.2 _ hr hx
  · exact h ▸ hx.trans hu.2.1

private theorem upper (g : Grid) (hp : 1 ≤ g.prec) (mode : RoundingMode) (s : Bool)
    {r x : ℚ} (hr : g.Rep r) (hx : 0 ≤ x) (hi : x ≤ r) : g.roundMagQ mode s x ≤ r := by
  obtain ⟨d, u, hd, hu, h | h⟩ :=
    (g.roundMagQ_spec hp mode s hx).bounds
  · exact h ▸ hd.2.1.trans hi
  · exact h ▸ hu.2.2 _ hr hi

private theorem large (f : BinFormat) (rc : RoundingMode) (s : Bool) {x : ℚ}
    (big : f.maxFinite < (2 : ℚ)^(2048 : ℤ)) (hx : (2 : ℚ)^(2048 : ℤ) ≤ x) :
    roundQ f .afterRounding rc s x =
      (overflowResult f rc s, { overflow := true, inexact := true }) := by
  have em : f.emin ≤ 2048 := by unfold BinFormat.emin; omega
  have hq : f.qmin ≤ 2048 := by unfold BinFormat.qmin; have := f.two_le_prec; omega
  have hg := rep_pow f.grid f.one_le_prec 2048 (by simpa [Grid.Admits, BinFormat.grid])
  have hu :=
    rep_pow f.gridUnbounded f.one_le_prec 2048 (by simp [Grid.Admits, BinFormat.gridUnbounded])
  have ov := big.trans_le (lower _ f.one_le_prec rc s hg hx)
  have nt : ¬ Tiny f .afterRounding x (f.gridUnbounded.roundMagQ rc s x) := by
    simp only [Tiny, Rat.cast_id, not_lt]
    exact (zpow_le_zpow_right₀ (by norm_num) em).trans (lower _ f.one_le_prec rc s hu hx)
  simp [roundQ, ov, nt]

private theorem least (q e : ℤ) (n : Nat) (hn : n ≠ 0) (he : q ≤ e) :
    (2 : ℚ)^q ≤ (n : ℚ) * 2^e := by
  have h : (1 : ℚ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  exact (zpow_le_zpow_right₀ (by norm_num) he).trans (le_mul_of_one_le_left (by positivity) h)

private theorem least_rep (f : BinFormat) {x : ℚ} (h : f.grid.Rep x) (hx : x ≠ 0) :
    (2 : ℚ)^f.qmin ≤ x := by
  obtain ⟨n, e, _, he, rfl⟩ := h
  exact least _ _ n (by rintro rfl; simp at hx) (he _ rfl)

private theorem small (f : BinFormat) (rc : RoundingMode) (s : Bool) {x : ℚ}
    (hmax : (2 : ℚ)^f.qmin ≤ f.maxFinite) (hx : 0 < x) (hi : 2*x < 2^f.qmin) :
    roundQ f .afterRounding rc s x =
      (.fin s (pickBy rc s True False True 0 (2^f.qmin)),
        { underflow := true, inexact := true }) := by
  let q : ℚ := 2^f.qmin
  have hq : x < q := by dsimp [q]; linarith
  have hg := rep_pow f.grid f.one_le_prec f.qmin (by simp [Grid.Admits, BinFormat.grid])
  have hu :=
    rep_pow f.gridUnbounded f.one_le_prec f.qmin (by simp [Grid.Admits, BinFormat.gridUnbounded])
  have ht : Tiny f .afterRounding x (f.gridUnbounded.roundMagQ rc s x) := by
    simp only [Tiny, Rat.cast_id]
    apply (upper _ f.one_le_prec rc s hu hx.le hq.le).trans_lt
    apply zpow_lt_zpow_right₀ (by norm_num)
    unfold BinFormat.qmin; have := f.two_le_prec; omega
  have spec := f.grid.roundMagQ_spec f.one_le_prec rc s hx.le
  have ov := not_lt.mpr ((upper _ f.one_le_prec rc s hg hx.le hq.le).trans hmax)
  have ne : f.grid.roundMagQ rc s x ≠ x := fun h =>
    (not_le.mpr hq) (least_rep f (h ▸ spec.rep) hx.ne')
  obtain ⟨d, u, hd, huu, hr⟩ := spec
  have ed : d = 0 := by
    by_contra h
    exact (not_le.mpr hq) ((least_rep f hd.1 h).trans hd.2.1)
  have eu : u = q := le_antisymm (huu.2.2 _ hg hq.le) (least_rep f huu.1 (hx.trans_le huu.2.1).ne')
  have near : x - 0 < q - x := by dsimp [q]; linarith
  simp [roundQ, ov, ht, ne, hx.ne']
  rw [hr, ed, eu]
  cases rc <;> simp only [pick, pickBy, near, ↓reduceIte, q]

private theorem least_input {F : Interchange} (b : Fields) (s : Bool) (m : ℚ)
    (h : F.decode b = .fin s m) (hm : m ≠ 0) : (2 : ℚ)^F.fmt.qmin ≤ m := by
  unfold Interchange.decode at h
  split at h
  · split at h <;> contradiction
  · split at h
    · cases h
      exact least _ _ _ (by intro hn; simp [hn] at hm) le_rfl
    · cases h
      exact least _ _ _ (by positivity) (by omega)

private theorem limits (F : Interchange)
    (h : F = .binary16 ∨ F = .binary32 ∨ F = .binary64) :
    (2 : ℚ)^F.fmt.qmin ≤ F.fmt.maxFinite ∧ F.fmt.maxFinite < (2 : ℚ)^(2048 : ℤ) ∧
    (2 : ℚ)^(2048 : ℤ) ≤ 2^F.fmt.qmin * 2^(4096 : ℤ) ∧
    2 * (F.fmt.maxFinite * 2^(-4096 : ℤ)) < (2 : ℚ)^F.fmt.qmin := by
  rcases h with rfl | rfl | rfl <;> decide +kernel

private theorem clip_round (F : Interchange)
    (h : F = .binary16 ∨ F = .binary32 ∨ F = .binary64)
    (rc : RoundingMode) (s : Bool) (m : ℚ) (n : ℤ)
    (lo : 2^F.fmt.qmin ≤ m) (hi : m ≤ F.fmt.maxFinite) :
    roundQ F.fmt .afterRounding rc s (m * 2^(max (-4096) (min 4096 n))) =
      roundQ F.fmt .afterRounding rc s (m * 2^n) := by
  obtain ⟨hmax, hb, hbig, hsmall⟩ := limits F h
  have hm : 0 < m := lt_of_lt_of_le (by positivity) lo
  by_cases up : 4096 ≤ n
  · rw [min_eq_left up, max_eq_right (by omega)]
    have ge (k : ℤ) (hk : 4096 ≤ k) : (2 : ℚ)^(2048 : ℤ) ≤ m * 2^k :=
      hbig.trans (mul_le_mul lo (zpow_le_zpow_right₀ (by norm_num) hk) (by positivity) hm.le)
    rw [large _ _ _ hb (ge _ le_rfl), large _ _ _ hb (ge _ up)]
  rw [min_eq_right (le_of_not_ge up)]
  by_cases down : n ≤ -4096
  · rw [max_eq_left down]
    have lt (k : ℤ) (hk : k ≤ -4096) : 2 * (m * 2^k) < 2^F.fmt.qmin := by
      apply lt_of_le_of_lt _ hsmall
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul hi (zpow_le_zpow_right₀ (by norm_num) hk) (by positivity) (hm.le.trans hi)
    rw [small _ _ _ hmax (by positivity) (lt _ le_rfl),
      small _ _ _ hmax (by positivity) (lt _ down)]
  rw [max_eq_right (le_of_not_ge down)]

theorem scale_clip {F : Interchange}
    (h : F = .binary16 ∨ F = .binary32 ∨ F = .binary64)
    (rc : RoundingMode) (x : Binary F) (n : ℤ) :
    x.scaleBWith rc (max (-4096) (min 4096 n)) = x.scaleBWith rc n := by
  unfold Binary.scaleBWith
  cases hd : x.datum with
  | nan _ | inf _ => rfl
  | fin s m =>
    by_cases hm : m = 0
    · simp [Binary.exactScaleB, hm]
    have lo := least_input x.fields s m hd hm
    have hi := CoreBridge.decode_fin_le F x.bits.toNat hd
    have pos : 0 < m := lt_of_lt_of_le (by positivity) lo
    have abs_eq (k : ℤ) : |m * 2^k| = m * 2^k := abs_of_pos (by positivity)
    simp only [Binary.exactScaleB, hm, ↓reduceIte, Binary.deliver, deliverQ, abs_eq,
      clip_round F h rc s m n lo hi]

end Silmaril.Proofs.X86.Intrinsics.Special
