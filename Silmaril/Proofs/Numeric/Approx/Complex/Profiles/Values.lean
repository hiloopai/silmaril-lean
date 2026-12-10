module

public import Silmaril.Numeric.Approx.Complex.Profiles.Defs
public import Silmaril.Numeric.Approx.Complex.Bounds.Thms

public section

namespace Silmaril.Proofs.Numeric.Approx.Complex.Profiles

open Silmaril.Numeric Silmaril.Numeric.Approx Silmaril.Numeric.Approx.Rect Ieee754

variable {α κ : Type*} {F : Std.Interchange}

theorem classify_finite (z : Rect (General κ)) (q : Rect κ) :
    z.classify = .finite q ↔ z.finitePair? = some q := by
  obtain ⟨a, b⟩ := z
  rcases a with (_ | (_ | a)) | _ <;> rcases b with (_ | (_ | b)) | _ <;>
    simp [Rect.classify, infiniteAxis, finitePair?]

theorem classify_infinity (z : Rect (General κ)) :
    z.classify = .infinity ↔ infiniteAxis z.re = true ∨ infiniteAxis z.im = true := by
  unfold Rect.classify
  cases z.finitePair? <;> cases infiniteAxis z.re <;> simp

theorem finite_div (a b : Rect ℚ) (h : b ≠ 0) :
    (a.scaledDiv? b).map Sphere.finite = some ((Sphere.finite a).div (.finite b)) := by
  rw [scaledDiv?_eq a b h]
  simp [Sphere.div, h]

theorem signedZero_fields (s : Bool) : (signedZero F s).fields = ⟨s, 0, 0⟩ :=
  Binary.fields_ofFields _ (by positivity) (by positivity)

theorem signedZero_datum (s : Bool) : (signedZero F s).datum = .fin s 0 := by
  rw [Binary.datum, signedZero_fields]
  have hn : 0 ≠ F.expMax := by
    have h := F.two_le_pow
    have he := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.sub_le F.w 1)
    unfold Std.Interchange.expMax
    omega
  simp [Std.Interchange.decode, hn]

theorem positiveInf_datum : (positiveInf F).datum = .inf false :=
  (Binary.deliver_spec (F := F) .nearestTiesToEven (.inf false false)).1

theorem sphere_projected (s : Bool) :
    (Rect.mk (positiveInf F) (signedZero F s)).sphere = .infinity := by
  unfold sphere
  apply (classify_infinity _).mpr
  left
  change infiniteAxis (Formats.datumExact (positiveInf F).datum) = true
  rw [positiveInf_datum]
  rfl

theorem cproj_idempotent (z : Rect (Binary F)) : z.cproj.cproj = z.cproj := by
  by_cases h : z.sphere = .infinity <;>
    simp [cproj, h, sphere_projected, signedZero_fields]

theorem cutRoot_sq {a : ℝ} (h : 0 ≤ a) (s : Bool) :
    cutRoot a s ^ 2 = (-a : ℝ) := by
  cases s <;> apply Complex.ext <;>
    simp [cutRoot, pow_two, Complex.mul_re, Complex.mul_im, Real.mul_self_sqrt h]

theorem cutRoot_ne {a : ℝ} (h : 0 < a) : cutRoot a true ≠ cutRoot a false := by
  intro he
  have hi := congrArg Complex.im he
  have hp := Real.sqrt_pos.2 h
  exact ne_of_lt ((neg_neg_of_pos hp).trans hp) hi

private theorem neg_datum (x : Binary F) : (-x).datum = x.datum.neg := by
  simp only [Binary.datum, Binary.fields_neg, Std.Interchange.decode]
  split_ifs <;> rfl

private theorem datum_neg_neg (d : Std.Datum) : d.neg.neg = d := by
  cases d <;> simp [Std.Datum.neg]

theorem cut_delivery {z : Rect (Binary F)} {a : ℚ} {lower : Bool}
    (hr : z.re.datum = .fin true a) (ha : 0 < a) (hi : z.im.datum = .fin lower 0) :
    ∃ w, z.axisSqrt? = some w ∧ w.re.datum = .fin false 0 ∧
      Std.RoundSpec F.fmt .afterRounding .nearestTiesToEven false (Real.sqrt (a : ℝ))
        (if lower then w.im.datum.neg else w.im.datum)
        (Binary.sqrtWith .nearestTiesToEven (-z.re)).flags := by
  have hd : (-z.re).datum = .fin false a := by rw [neg_datum, hr]; rfl
  have hs := Binary.sqrtWith_spec .nearestTiesToEven (-z.re)
  rw [hd] at hs
  simp only [Std.exactSqrt, ha.ne', ite_false, Bool.false_eq_true, Std.Deliver,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hs
  let r := Binary.sqrt (-z.re)
  refine ⟨⟨signedZero F false, if lower then -r else r⟩, ?_, signedZero_datum false, ?_⟩
  · simp [axisSqrt?, hr, hi, ha.ne', r]
  · cases lower <;> simpa [neg_datum, datum_neg_neg, r] using hs

end Silmaril.Proofs.Numeric.Approx.Complex.Profiles
