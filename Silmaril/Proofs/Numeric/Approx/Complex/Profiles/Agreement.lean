module

public import Silmaril.Numeric.Approx.Complex.Profiles.Defs
public import Silmaril.Numeric.Approx.Complex.Bounds.Thms
import Silmaril.Numeric.Ieee754.Precision.Binary.Thms
import Mathlib.Tactic.Ring

public section

namespace Silmaril.Proofs.Numeric.Approx.Complex.Profiles

open Silmaril.Numeric Silmaril.Numeric.Approx Silmaril.Numeric.Approx.Rect
open Ieee754 Ieee754.Std

variable {F : Interchange} {x y : Binary F} {a b : ℚ}

private abbrev obs (x : Binary F) := Formats.datumExact x.datum
private abbrev fin (q : ℚ) : General ℚ := .num (Extended.finite q)
private abbrev rnd (F : Interchange) (q : ℚ) :=
  obs (Binary.ofRatWith (F := F) .nearestTiesToEven q).value

private theorem unpack (h : obs x = fin a) :
    ∃ s m, x.datum = .fin s m ∧ 0 ≤ m ∧ Std.signed s m = a := by
  have hv : toValue x.datum = Value.finite a := congrArg toValue h
  obtain ⟨s, m, hd, hm⟩ := (Formats.datum_finite_iff _ _).mp hv
  exact ⟨s, m, hd, F.encoding.decode_nonneg _ _ _ hd, Rat.cast_injective hm⟩

private theorem unpack_pair {z : Rect (Binary F)} {q : Rect ℚ} (h : z.exact? = some q) :
    obs z.re = fin q.re ∧ obs z.im = fin q.im := by
  change (Rect.mk (obs z.re) (obs z.im)).finitePair? = some q at h
  generalize obs z.re = a at *
  generalize obs z.im = b at *
  rcases a with (_ | (_ | a)) | _ <;> rcases b with (_ | (_ | b)) | _ <;>
    simp only [finitePair?, reduceCtorEq, Option.some.injEq] at h
  subst q
  exact ⟨rfl, rfl⟩

private theorem rnd_exact (h : (Formats.Floating.binary F.fmt).Contains a) :
    rnd F a = fin a := by
  unfold rnd obs
  rw [(Formats.binary_exact .nearestTiesToEven h).1]
  by_cases ha : a < 0
  · simp [Formats.datumExact, Std.signed, ha, abs_of_neg ha, fin]
  · simp [Formats.datumExact, Std.signed, ha, abs_of_nonneg (le_of_not_gt ha), fin]

private theorem zero_obs (s : Bool) :
    obs (Binary.deliver F .nearestTiesToEven (.num s 0)).value = fin 0 := by
  have hr := roundQ_spec F.fmt .afterRounding .nearestTiesToEven s (le_refl (0 : ℚ))
  rw [Precision.roundQ_exact F.fmt.grid.rep_zero F.fmt.maxFinite_pos.le] at hr
  have hv := Binary.deliver_num_spec (F := F) .nearestTiesToEven s (le_refl (0 : ℚ))
  unfold obs
  rw [(hv.unique hr).1]
  simp [Formats.datumExact, Std.signed, fin]

private theorem num_obs (s : Bool) {m : ℚ} (hm : 0 ≤ m) :
    obs (Binary.deliver F .nearestTiesToEven (.num s m)).value = rnd F (Std.signed s m) := by
  rcases hm.eq_or_lt with rfl | hm
  · simp [rnd, Std.signed, Binary.ofRatWith, zero_obs]
  · cases s <;> simp [rnd, Binary.ofRatWith, Std.signed, abs_of_pos hm, hm, not_lt.mpr hm.le]

private theorem ofSigned_obs (v : ℚ) (s : Bool) :
    obs (Binary.deliver F .nearestTiesToEven (ofSigned v s)).value = rnd F v := by
  by_cases h : v = 0
  · subst v
    simp [ofSigned, rnd, Binary.ofRatWith, zero_obs]
  · simp [ofSigned, h, rnd, Binary.ofRatWith]

private theorem mul_obs (hx : obs x = fin a) (hy : obs y = fin b)
    (hf : (Formats.Floating.binary F.fmt).Contains (a * b)) :
    obs (x * y) = fin (a * b) := by
  obtain ⟨s, m, hd, hm, rfl⟩ := unpack hx
  obtain ⟨t, n, he, hn, rfl⟩ := unpack hy
  rw [← rnd_exact hf]
  change obs (Binary.deliver F .nearestTiesToEven (exactMul x.datum y.datum)).value = _
  rw [hd, he]
  change obs (Binary.deliver F .nearestTiesToEven (.num (s ^^ t) (m * n))).value = _
  rw [num_obs _ (mul_nonneg hm hn)]
  cases s <;> cases t <;> simp [Std.signed]

private theorem add_obs (hx : obs x = fin a) (hy : obs y = fin b) :
    obs (x + y) = rnd F (a + b) := by
  obtain ⟨s, m, hd, _, rfl⟩ := unpack hx
  obtain ⟨t, n, he, _, rfl⟩ := unpack hy
  change obs (Binary.deliver F .nearestTiesToEven (Std.exactAdd .nearestTiesToEven x.datum y.datum)).value = _
  rw [hd, he]
  exact ofSigned_obs _ _

private theorem sub_obs (hx : obs x = fin a) (hy : obs y = fin b) :
    obs (x - y) = rnd F (a - b) := by
  obtain ⟨s, m, hd, _, rfl⟩ := unpack hx
  obtain ⟨t, n, he, _, rfl⟩ := unpack hy
  change obs (Binary.deliver F .nearestTiesToEven (Std.exactSub .nearestTiesToEven x.datum y.datum)).value = _
  rw [hd, he]
  change obs (Binary.deliver F .nearestTiesToEven
    (ofSigned (Std.signed s m + Std.signed (!t) n) (sumZeroSign .nearestTiesToEven s (!t)))).value = _
  rw [ofSigned_obs]
  cases t <;> simp [Std.signed, sub_eq_add_neg]

private theorem div_obs (hx : obs x = fin a) (hy : obs y = fin b) (h : b ≠ 0) :
    obs (x / y) = rnd F (a / b) := by
  obtain ⟨s, m, hd, hm, rfl⟩ := unpack hx
  obtain ⟨t, n, he, hn, rfl⟩ := unpack hy
  have hn' : n ≠ 0 := by rintro rfl; simp [Std.signed] at h
  change obs (Binary.deliver F .nearestTiesToEven (Std.exactDiv x.datum y.datum)).value = _
  rw [hd, he]
  simp only [Std.exactDiv, nanOutcome, List.any_cons, List.any_nil, Std.Datum.isNaN, Bool.false_or,
    Bool.false_eq_true, ite_false, hn']
  rw [num_obs _ (div_nonneg hm hn)]
  cases s <;> cases t <;> simp [Std.signed, neg_div, div_neg]

variable {z w : Rect (Binary F)} {u v : Rect ℚ}

theorem scalarMul_agrees (hz : z.exact? = some u) (hw : w.exact? = some v)
    (hf : MulFits F u v) :
    (z.scalarMul w).map (toGeneralExact (κ := ℚ)) =
      (((u.scaledMul v).roundWith F .nearestTiesToEven).map Result.value).map toGeneralExact := by
  rw [scaledMul_eq]
  obtain ⟨a, b⟩ := unpack_pair hz
  obtain ⟨c, d⟩ := unpack_pair hw
  exact congrArg₂ Rect.mk (sub_obs (mul_obs a c hf.rr) (mul_obs b d hf.ii))
    (add_obs (mul_obs a d hf.ri) (mul_obs b c hf.ir))

theorem scalarDiv_agrees (hz : z.exact? = some u) (hw : w.exact? = some v)
    (hf : DivFits F u v) (hv : v ≠ 0) :
    (u.scaledDiv? v).map (fun q =>
      ((q.roundWith F .nearestTiesToEven).map Result.value).map (toGeneralExact (κ := ℚ))) =
        some ((z.scalarDiv w).map toGeneralExact) := by
  rw [scaledDiv?_eq u v hv, Option.map_some]
  obtain ⟨a, b⟩ := unpack_pair hz
  obtain ⟨c, d⟩ := unpack_pair hw
  have hd := (add_obs (mul_obs c c hf.reSq) (mul_obs d d hf.imSq)).trans (rnd_exact hf.denom)
  have hr := (add_obs (mul_obs a c hf.rr) (mul_obs b d hf.ii)).trans (rnd_exact hf.reNum)
  have hi := (sub_obs (mul_obs b c hf.ir) (mul_obs a d hf.ri)).trans (rnd_exact hf.imNum)
  have hn : v.normSq ≠ 0 := by
    intro he
    apply hv
    unfold Rect.normSq at he
    have re : v.re = 0 := by nlinarith [sq_nonneg v.im]
    have im : v.im = 0 := by nlinarith [sq_nonneg v.re]
    exact congrArg₂ Rect.mk re im
  have he : scale v.normSq⁻¹ (u.mul v.conj) =
      rect[(u.re * v.re + u.im * v.im) / v.normSq, (u.im * v.re - u.re * v.im) / v.normSq] := by
    simp only [Rect.scale, Rect.mul, Rect.conj, div_eq_mul_inv]
    congr 1 <;> ring
  rw [he]
  exact congrArg some (congrArg₂ Rect.mk (div_obs hr hd hn) (div_obs hi hd hn)).symm

end Silmaril.Proofs.Numeric.Approx.Complex.Profiles
