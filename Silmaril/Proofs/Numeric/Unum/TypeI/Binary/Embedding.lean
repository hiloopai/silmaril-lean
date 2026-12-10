module

public import Silmaril.Numeric.Unum.TypeI.Binary.Defs
import Silmaril.Numeric.Unum.TypeI.Thms
import Silmaril.Numeric.Exact.Thms
import Silmaril.Numeric.Unum.TypeI.Enclosure.Thms

/-! Compare fixed-width lattice coordinates with the IEEE field decoder. -/

public section

namespace Silmaril.Proofs.Numeric.Unum.TypeI.Binary

open Silmaril.Numeric Silmaril.Numeric.Unum.TypeI Word
open Ieee754.Std Approx

private theorem scale_eq (F : Interchange) (e : Nat) :
    scale F.w F.t e = (if e = 0 then F.fmt.qmin else (e : Int) - 1 + F.fmt.qmin) := by
  simp only [scale, BinFormat.qmin, BinFormat.emin, Interchange.fmt]
  split <;> omega

theorem ofBinary_spec {E : Env} {F : Interchange} (h : E.fits F) (x : Ieee754.Binary F) :
    (ofBinary h x).Represents x.datum := by
  unfold ofBinary Ieee754.Binary.datum Interchange.decode
  by_cases he : x.fields.exp = F.expMax
  · by_cases hf : x.fields.frac = 0 <;> simp [he, hf, Represents, special, kind]
  · have ht : x.fields.exp ≠ 2 ^ F.w - 1 := he
    simp only [he, ↓reduceIte]
    by_cases hz : x.fields.exp = 0
    · rw [ite_eq_left hz]
      simp only [Represents, kind, ht, false_and, Bool.false_eq_true, ↓reduceIte, true_and]
      simp [near, magnitude, coefficient, scale_eq, hz]
    · rw [ite_eq_right hz]
      simp [Represents, kind, ht, near, magnitude, coefficient, scale_eq, hz]

theorem enclose_ofBinary {E : Env} {F : Interchange} (h : E.fits F) (x : Ieee754.Binary F) :
    enclose (ofBinary h x) = {match x.datum with
      | .fin s m => toValue (signed s m)
      | .inf s => if s then Value.negInf else Value.posInf
      | .nan _ => .nan} := by
  have spec := ofBinary_spec h x
  cases hd : x.datum <;> rw [hd] at spec
  · exact enclose_nan _ spec.1
  · rw [enclose_infinity _ spec.1, spec.2]
  · rw [enclose_point _ spec.1, spec.2.1, spec.2.2]
    rfl

theorem enclose_adjacent {E : Env} {F : Interchange} (h : E.fits F) (x y : Ieee754.Binary F)
    {s : Bool} {a b : ℚ} (hx : x.datum = .fin s a) (hy : y.datum = .fin s b)
    (next : (y.fields.exp = x.fields.exp ∧ y.fields.frac = x.fields.frac + 1) ∨
      (x.fields.frac + 1 = 2 ^ F.t ∧ y.fields.exp = x.fields.exp + 1 ∧ y.fields.frac = 0)) :
    enclose {ofBinary h x with ubit := true} =
      Value.finite '' (if s then Set.Ioo (-(b : ℝ)) (-(a : ℝ)) else Set.Ioo (a : ℝ) (b : ℝ)) := by
  have finite_exp (z : Ieee754.Binary F) (q : ℚ) (hz : z.datum = .fin s q) :
      z.fields.exp ≠ F.expMax := by
    intro he
    simp only [Ieee754.Binary.datum, Interchange.decode, he, ↓reduceIte] at hz
    split at hz <;> contradiction
  have ex := finite_exp x a hx
  have ey := finite_exp y b hy
  have gap : ({ofBinary h x with ubit := true} : Word E).kind = .gap := by
    simp only [ofBinary, ex, ↓reduceIte]
    simp [kind, show x.fields.exp ≠ 2 ^ F.w - 1 from ex]
  have step : (ofBinary h x).far = (ofBinary h y).near := by
    simp only [ofBinary, ex, ey, ↓reduceIte, far, near]
    rcases next with ⟨he, hf⟩ | ⟨hc, he, hf⟩
    · rw [he, hf]
    · rw [he, hf, hc, carry]
  have sx := ofBinary_spec h x
  have sy := ofBinary_spec h y
  rw [hx] at sx
  rw [hy] at sy
  rw [enclose_gap _ gap]
  change Value.finite '' (if (ofBinary h x).sign then
    Set.Ioo (-(ofBinary h x).far.toReal) (-(ofBinary h x).near.toReal) else
    Set.Ioo (ofBinary h x).near.toReal (ofBinary h x).far.toReal) = _
  rw [sx.2.1, step]
  simp only [Dyadic.toReal, sx.2.2, sy.2.2]

end Silmaril.Proofs.Numeric.Unum.TypeI.Binary
