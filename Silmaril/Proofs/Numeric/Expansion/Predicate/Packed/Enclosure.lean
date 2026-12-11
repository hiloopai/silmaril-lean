module

public import Silmaril.Numeric.Expansion.Predicate.Packed.Defs
import Silmaril.Numeric.Expansion.Filter.Packed.Thms
import Mathlib.Tactic.Linarith

public section

namespace Silmaril.Proofs.Numeric.Expansion.Predicate.Packed

open Silmaril.Numeric.Expansion.Filter Silmaril.Numeric.Expansion.Filter.Packed
open Silmaril.Numeric.Expansion.Predicate.Packed
open Silmaril.Numeric.Expansion.Predicate (determinant)

private def α : ℚ := (1 + v) ^ 3 - 1
private def A : ℚ := (3 + 16 * u) * u

private theorem v_pos : 0 < v := by decide +kernel
private theorem v_lt_one : v < 1 := by decide +kernel
private theorem A_pos : 0 < A := by decide +kernel
private theorem α_pos : 0 < α := by decide +kernel

/-- Slack for both rounds in the threshold and the final determinant subtraction. -/
private theorem slack : α * (1 + v) ^ 2 ≤ (1 - v) * A := by decide +kernel

theorem ccwerrboundA_value : value ccwerrboundA = (3 + 16 * u) * u := by decide +kernel

private theorem abs_le_of_close {q r : ℚ} (h : Close q r) : |q| ≤ (1 + v) * |r| := by
  unfold Close at h
  linarith only [abs_sub_abs_le_abs_sub q r, h]

private theorem nonneg_of_close {q r : ℚ} (hq : 0 ≤ q) (h : Close q r) : 0 ≤ r := by
  by_contra! hn
  unfold Close at h
  rw [abs_of_neg hn, abs_of_nonneg (by linarith : 0 ≤ q - r)] at h
  linarith only [hq, h, mul_lt_mul_of_pos_right v_lt_one (neg_pos.mpr hn)]

/-- Two coordinate subtractions and one product, measured against the rounded product. -/
private theorem product_error {x y X Y L : ℚ} (hx : Close x X) (hy : Close y Y)
    (hl : Close (X * Y) L) : |x * y - L| ≤ α * |L| := by
  have hv := v_pos
  have hy' := abs_le_of_close hy
  have hl' := abs_le_of_close hl
  unfold Close at hx hy hl
  calc
    _ = |(x - X) * y + X * (y - Y) + (X * Y - L)| := by congr 1; ring
    _ ≤ |(x - X) * y| + |X * (y - Y)| + |X * Y - L| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ (v * |X|) * ((1 + v) * |Y|) + |X| * (v * |Y|) + v * |L| := by
      rw [abs_mul, abs_mul]
      gcongr
    _ = v * (2 + v) * |X * Y| + v * |L| := by rw [abs_mul]; ring
    _ ≤ v * (2 + v) * ((1 + v) * |L|) + v * |L| := by gcongr
    _ = _ := by unfold α; ring

/-- Both the sum and its multiplication by A may round down. -/
private theorem threshold_bound {S s B : ℚ} (hS : 0 ≤ S) (hs : Close S s)
    (hb : Close (A * s) B) : 0 ≤ B ∧ α * S ≤ (1 - v) * B := by
  have hs0 := nonneg_of_close hS hs
  have hAs := mul_nonneg A_pos.le hs0
  have hb0 := nonneg_of_close hAs hb
  have h₁ := abs_le_of_close hs
  have h₂ := abs_le_of_close hb
  rw [abs_of_nonneg hS, abs_of_nonneg hs0] at h₁
  rw [abs_of_nonneg hAs, abs_of_nonneg hb0] at h₂
  refine ⟨hb0, le_of_mul_le_mul_right ?_ A_pos⟩
  have hv := v_pos
  have ha := α_pos
  have hA := A_pos
  calc
    _ ≤ α * ((1 + v) * s) * A := by gcongr
    _ = α * (1 + v) * (A * s) := by ring
    _ ≤ α * (1 + v) * ((1 + v) * B) := by gcongr
    _ = (α * (1 + v) ^ 2) * B := by ring
    _ ≤ ((1 - v) * A) * B := mul_le_mul_of_nonneg_right slack hb0
    _ = _ := by ring

private theorem determinant_error {l r L R C s B : ℚ} (hl : |l - L| ≤ α * |L|)
    (hr : |r - R| ≤ α * |R|) (hc : Close (L - R) C)
    (hs : Close (|L| + |R|) s) (hb : Close (A * s) B) :
    0 ≤ B ∧ |l - r - C| ≤ (1 - v) * B + v * |C| := by
  obtain ⟨hb0, ht⟩ := threshold_bound (by positivity) hs hb
  refine ⟨hb0, ?_⟩
  calc
    _ = |((l - L) - (r - R)) + (L - R - C)| := by congr 1; ring
    _ ≤ |l - L| + |r - R| + |L - R - C| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ α * |L| + α * |R| + v * |C| := add_le_add (add_le_add hl hr) hc
    _ ≤ _ := by rw [← mul_add]; exact add_le_add_left ht _

theorem enclosure {a b c : Point64} (ha : a.Finite) (hb : b.Finite) (hc : c.Finite)
    {e : Estimate} (he : estimate? a b c = some e) :
    Finite e.center ∧ Finite e.threshold ∧ 0 ≤ value e.threshold ∧
      |determinant a b c - value e.center| ≤ (1 - v) * value e.threshold + v * |value e.center| := by
  simp only [estimate?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at he
  obtain ⟨_, hax, _, hby, _, hay, _, hbx, _, hl, _, hr, _, hd, _, hs, _, ht, rfl⟩ := he
  obtain ⟨fax, eax⟩ := sub_spec ha.1 hc.1 hax
  obtain ⟨fby, eby⟩ := sub_spec hb.2 hc.2 hby
  obtain ⟨fay, eay⟩ := sub_spec ha.2 hc.2 hay
  obtain ⟨fbx, ebx⟩ := sub_spec hb.1 hc.1 hbx
  obtain ⟨fl, el⟩ := mul_spec fax fby hl
  obtain ⟨fr, er⟩ := mul_spec fay fbx hr
  obtain ⟨fd, ed⟩ := sub_spec fl fr hd
  obtain ⟨fs, es⟩ := sumAbs_spec fl fr hs
  obtain ⟨ft, et⟩ := mul_spec (show Finite ccwerrboundA by decide +kernel) fs ht
  rw [ccwerrboundA_value] at et
  exact ⟨fd, ft, determinant_error (product_error eax eby el) (product_error eay ebx er)
    ed es et⟩

end Silmaril.Proofs.Numeric.Expansion.Predicate.Packed
