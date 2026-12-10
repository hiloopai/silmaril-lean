module

public import Silmaril.Numeric.Expansion.Integration.Packed.Linear.Defs
public import Silmaril.Proofs.Numeric.Expansion.Integration.Packed.Linear.Gap
import Silmaril.Numeric.Expansion.Integration.Packed.Thms
import Silmaril.Numeric.Expansion.Filter.Thms
import Silmaril.Numeric.EFT.Add.Thms
import Silmaril.Numeric.Ieee754.Thms
import Silmaril.Numeric.Ieee754.Precision.Binary.Thms
import Silmaril.Numeric.Expansion.Linear.Thms
import Silmaril.Numeric.EFT.Product.Fused.Thms
import Mathlib.Tactic.Linarith

/-! Packed ordered addition, exact residuals and local gap laws. -/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Integration.Packed.Linear

open Silmaril.Numeric Silmaril.Numeric.Ieee754 Silmaril.Numeric.Expansion
open Silmaril.Numeric.Expansion.Integration.Packed Silmaril.Numeric.Expansion.Integration.Packed.Linear
open Silmaril.Numeric.Expansion.Linear (FastExact FastGaps SumZero TightHigh call? call_iff)
open EFT.Product

variable {x y : Binary64} {p : Pair Binary64} {q : ℚ}

private theorem magnitude {s : Bool} (hd : x.datum = .fin s q) : |val x| = q := by
  have h := Std.Grid.rep_nonneg (Precision.datum_finite hd).1
  cases s <;> simp [val, Filter.value, hd, Std.signed, abs_of_nonneg h]

theorem index_le (hx : Finite x) (hy : Finite y) :
    x.magnitudeIndex ≤ y.magnitudeIndex ↔ |val x| ≤ |val y| := by
  obtain ⟨_, _, ha⟩ := (Filter.finite_iff x).mp hx
  obtain ⟨_, _, hb⟩ := (Filter.finite_iff y).mp hy
  rw [magnitude ha, magnitude hb, ← not_lt, Binary.magnitudeIndex_lt_iff hb ha, not_lt]

theorem call_eq_fast (x y : Binary64) : call? ops fastCore? x y = fast? x y := by
  unfold call? fast?
  by_cases hf : Finite x ∧ Finite y ∧ Finite (x + y)
  · have ho : y.magnitudeIndex ≤ x.magnitudeIndex ↔ |ops.val y| ≤ |ops.val x| :=
      index_le hf.2.1 hf.1
    simp only [ho]
  · simp only [fastCore?, ite_eq_right hf, ite_self]

theorem fast_spec (h : fast? x y = some p) :
    Finite x ∧ Finite y ∧ |val y| ≤ |val x| ∧ p.hi = x + y ∧
      (EFT.Add.Sum.mk p.hi p.lo).Exact (val x + val y) := by
  rw [← call_eq_fast] at h
  obtain ⟨ho, h⟩ := call_iff.mp h
  unfold fastCore? at h
  split at h
  · rename_i hg
    cases Option.some.inj h
    exact ⟨hg.1, hg.2.1, ho, rfl, EFT.Add.fastTwoSum_spec (value_finite hg.1)
      (value_finite hg.2.1) ho (value_finite hg.2.2)⟩
  · contradiction

theorem observed (h : EFT.Add.value? x = some q) : Finite x ∧ val x = q := by
  unfold EFT.Add.value? at h
  split at h
  · rename_i s m hd
    exact ⟨(Filter.finite_iff x).mpr ⟨s, m, hd⟩, by simpa only [val, Filter.value, hd] using Option.some.inj h⟩
  · contradiction

theorem fast_exact (h : fast? x y = some p) : val p.hi + val p.lo = val x + val y := by
  obtain ⟨_, _, _, _, r, hh, _, hl⟩ := fast_spec h
  rw [(observed hh).2, (observed hl).2]
  abel

private theorem low_eq (h : val x = val y) (hx : val x ≠ 0) :
    bands.low x = bands.low y := by
  change ops.val x = ops.val y at h
  change ops.val x ≠ 0 at hx
  have hy : ops.val y ≠ 0 := h ▸ hx
  apply le_antisymm
  · rw [← multiple_iff hy, ← h, multiple_iff hx]
  · rw [← multiple_iff hx, h, multiple_iff hy]

private theorem high_eq (h : val x = val y) (hx : val x ≠ 0) :
    bands.high x = bands.high y := by
  change ops.val x = ops.val y at h
  change ops.val x ≠ 0 at hx
  have hy : ops.val y ≠ 0 := h ▸ hx
  apply le_antisymm
  · rw [high_le_iff hx, h, ← high_le_iff hy]
  · rw [high_le_iff hy, ← h, ← high_le_iff hx]

/-- In magnitude order the virtual addend is finite. Both algorithms have the
same head and the same numerical residual, regardless of zero signs. -/
theorem fast_separated (h : fast? x y = some p) : Separated ops bands x y p := by
  obtain ⟨hx, hy, ho, hh, r, hr, _, _⟩ := fast_spec h
  rw [hh] at hr
  have hv := EFT.Add.recover_exact (value_finite hx) (value_finite hy) ho hr
  let z : Pair Binary64 := ⟨x + y, (EFT.Add.twoSum x y).lo⟩
  have hz : ops.twoSum x y = some z := by
    change twoSum? x y = some z
    rw [twoSum?, ite_eq_left ⟨hx, hy, (observed hr).1, (observed hv).1⟩]
    rfl
  have hs := sumSeparated _ _ _ hz
  have hl : ops.val p.lo = ops.val z.lo := by
    have he : ops.val p.hi + ops.val p.lo = ops.val x + ops.val y := fast_exact h
    rw [hh] at he
    exact add_left_cancel (he.trans (sumExact _ _ _ hz).symm)
  change p.hi = z.hi at hh
  by_cases hn : ops.val p.lo = 0
  · exact ⟨hh ▸ hs.1, .inl hn, fun hne => (hne hn).elim⟩
  · simpa only [Separated, Inherits, hh, hl, low_eq hl hn, high_eq hl hn] using hs

theorem tight (hx : ops.val x ≠ 0) : 2 ^ (bands.high x - 1) ≤ |ops.val x| := by
  apply le_of_not_gt
  intro h
  have := (high_le_iff hx).mpr h
  omega

private theorem fast_small (h : fast? x y = some p) (hn : ops.val p.lo ≠ 0) :
    bands.high p.lo < bands.high x := by
  obtain ⟨hx, hy, ho, _, hz⟩ := fast_spec h
  obtain ⟨_, _, _, hl⟩ := show (EFT.Add.Sum.mk p.hi p.lo).Exact _ from hz
  have he := hz.tail_bound (value_finite hx) (value_finite hy) (value_finite (observed hl).1)
  change |ops.val p.lo| ≤ |ops.val x + ops.val y| * (2 : ℚ) ^ (-53 : ℤ) at he
  change |ops.val y| ≤ |ops.val x| at ho
  have hb : |ops.val p.lo| ≤ |ops.val x| / 2 := by
    have hu : (2 : ℚ) ^ (-53 : ℤ) ≤ 1 / 4 := by norm_num
    have hm := he.trans (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
    linarith only [hm, abs_add_le (ops.val x) (ops.val y), ho]
  have hx' : ops.val x ≠ 0 := by
    intro h0
    rw [h0, abs_zero, zero_div] at hb
    exact (not_le_of_gt (abs_pos.mpr hn)) hb
  have hh := (high_le_iff hx').mp le_rfl
  have hlt : |ops.val p.lo| < (2 : ℚ) ^ (bands.high x - 1) := by
    rw [zpow_sub₀ (by norm_num), zpow_one]
    linarith only [hb, hh]
  have := (high_le_iff hn).mpr hlt
  omega

private theorem exact_gap {s : ℚ} (hz : (EFT.Add.Sum.mk p.hi p.lo).Exact s)
    (hn : ops.val p.hi ≠ 0) (hl : ops.val p.lo ≠ 0) : bands.high p.lo < bands.low p.hi := by
  obtain ⟨r, hh, hr, he⟩ := hz
  have hv : val p.hi = r := (observed hh).2
  rw [← hv] at hr he
  exact gap hr (observed he).2 hn hl

theorem sum_gap (h : ops.twoSum x y = some p) (hl : ops.val p.lo ≠ 0) :
    bands.high p.lo < bands.low p.hi :=
  exact_gap (sum_spec h).2.2 ((sumSeparated _ _ _ h).2.2 hl).1 hl

theorem fast_gaps (h : fast? x y = some p) :
    Inherits ops bands x y p.hi ∧ Inherits ops bands x y p.lo ∧
      (ops.val p.lo ≠ 0 → ops.val p.hi ≠ 0 ∧
        bands.high p.lo < bands.low p.hi ∧ bands.high p.lo < bands.high x) := by
  obtain ⟨hh, hl, hg⟩ := fast_separated h
  refine ⟨hh, hl, fun hn => ?_⟩
  have he := (hg hn).1
  exact ⟨he, exact_gap (fast_spec h).2.2.2.2 he hn, fast_small h hn⟩

theorem product_round (h : ops.twoProduct x y = some p)
    (hn : ops.val p.hi ≠ 0 ∨ ops.val p.lo ≠ 0) :
    EFT.Add.Rounded Std.Interchange.binary64.fmt (ops.val x * ops.val y) (ops.val p.hi) ∧
      ops.val p.lo = ops.val x * ops.val y - ops.val p.hi := by
  obtain ⟨hx, hy, hv, _, he⟩ := product_spec h
  have hp : p.hi = x * y := by
    change twoProduct? x y = some p at h
    unfold twoProduct? at h
    split_ifs at h
    · cases Option.some.inj h
      rcases hn with hn | hn <;> exact (hn val_zero).elim
    · cases Option.some.inj h
      rfl
  have hr := Fused.mul_rounded (value_finite hx) (value_finite hy)
    (show EFT.Add.value? (x * y) = some (ops.val p.hi) by rw [← hp]; exact value_finite hv)
  exact ⟨hr, eq_sub_iff_add_eq'.mpr he⟩

theorem fused_round (h : fusedOps.twoProduct x y = some p) :
    EFT.Add.Rounded Std.Interchange.binary64.fmt (ops.val x * ops.val y) (ops.val p.hi) ∧
      ops.val p.lo = ops.val x * ops.val y - ops.val p.hi := by
  rw [fused_eq_checked] at h
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨_, _, _, hx, hy, _, hh, hr, he⟩ := (Fused.checked?_iff x y z).mp hz
  rw [← (observed hx).2, ← (observed hy).2, ← (observed hh).2] at hr he
  exact ⟨hr, (observed he).2⟩

theorem product_gap (h : ops.twoProduct x y = some p)
    (hh : ops.val p.hi ≠ 0) (hl : ops.val p.lo ≠ 0) : bands.high p.lo < bands.low p.hi := by
  obtain ⟨hr, he⟩ := product_round h (.inl hh)
  exact gap hr he hh hl

theorem fused_gap (h : fusedOps.twoProduct x y = some p)
    (hh : ops.val p.hi ≠ 0) (hl : ops.val p.lo ≠ 0) : bands.high p.lo < bands.low p.hi := by
  obtain ⟨hr, he⟩ := fused_round h
  exact gap hr he hh hl

theorem fastExact : FastExact ops fastCore? := by
  intro x y p ho h
  exact fast_exact ((call_eq_fast x y) ▸ call_iff.mpr ⟨ho, h⟩)

theorem fastGaps : FastGaps ops fastCore? bands := by
  intro x y p ho h
  exact fast_gaps ((call_eq_fast x y) ▸ call_iff.mpr ⟨ho, h⟩)

theorem sumZero : SumZero ops := by
  intro x y p hy h
  have hb := (tail_le_inputs h).2
  rw [hy, abs_zero] at hb
  exact abs_nonpos_iff.mp hb

theorem tightHigh : TightHigh ops bands := fun _ hx => tight hx

end Silmaril.Proofs.Numeric.Expansion.Integration.Packed.Linear
