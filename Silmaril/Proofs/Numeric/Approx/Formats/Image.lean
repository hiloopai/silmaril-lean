module

public import Silmaril.Numeric.Approx.Formats.Defs
import Silmaril.Numeric.Approx.Core.Thms
import Silmaril.Numeric.FixedPoint.Thms
import Silmaril.Numeric.Ieee754.Decimal.Thms
import Silmaril.Numeric.Ieee754.X87Extended80.Thms
import Silmaril.Proofs.Numeric.Approx.Formats.Encoding
import Silmaril.Proofs.Numeric.Approx.Formats.Values

public section

namespace Silmaril.Proofs.Numeric.Approx.Formats

open Silmaril.Numeric.Approx Silmaril.Numeric.Approx.Formats
open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std
open Silmaril.Numeric

theorem binary_lawful (F : Interchange) : LawfulFormat (Binary F) where
  contains a r h := by
    obtain ⟨s, m, hd, he⟩ := (datum_finite_iff a.datum r).mp h
    exact ⟨_, he.symm, binary_grid hd⟩
  realizes q h := by
    refine ⟨(Binary.ofRatWith .nearestTiesToEven q).value, ?_⟩
    change toValue (Binary.ofRatWith (F := F) .nearestTiesToEven q).value.datum = _
    rw [(binary_exact .nearestTiesToEven h).1, toValue_fin, sign_abs]

theorem decimal_exact {F : DecimalFormat} (mode : RoundingMode) {q : ℚ}
    (h : (Floating.decimal F).Contains q) :
    (Decimal.ofRatWith (F := F) mode q).value.datum = .fin (decide (q < 0)) |q| ∧
      (Decimal.ofRatWith (F := F) mode q).flags = {} := by
  obtain ⟨n, hn, hv⟩ := decimal_contains.mp h
  exact (Decimal.ofRatWith_spec mode q).exact_of_fits n hn hv

theorem decimal_lawful (F : DecimalFormat) : LawfulFormat (Decimal F) where
  contains a r h := by
    obtain ⟨s, m, hd, he⟩ := (datum_finite_iff a.datum r).mp h
    refine ⟨_, he.symm, decimal_contains.mpr ?_⟩
    cases a with
    | finite t n hn =>
      obtain ⟨-, rfl⟩ := Datum.fin.inj hd
      exact ⟨n, hn, (abs_signed s (by unfold Decimal.Number.value Decimal.power; positivity)).symm⟩
    | inf | nan => contradiction
  realizes q h := by
    refine ⟨(Decimal.ofRatWith .nearestTiesToEven q).value, ?_⟩
    change toValue (Decimal.ofRatWith (F := F) .nearestTiesToEven q).value.datum = _
    rw [(decimal_exact .nearestTiesToEven h).1, toValue_fin, sign_abs]

theorem fixed_lawful (F : FixedPoint.Format) : LawfulFormat (FixedPoint.Number F) where
  contains x r h := by
    exact ⟨x.toRat, (Value.finite_inj.mp h).symm,
      x.raw, x.word.toInt_bounds.1, x.word.toInt_bounds.2, rfl⟩
  realizes q h := by
    obtain ⟨k, hl, hu, rfl⟩ := h
    have hn : FixedPoint.Number.ofRaw? F k ≠ none := by
      rw [ne_eq, FixedPoint.Number.ofRaw?_eq_none_iff]
      exact not_or.mpr ⟨not_lt.mpr hl, not_lt.mpr hu⟩
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hn
    rw [(FixedPoint.Number.ofRaw?_eq_some_iff k x).mp hx]
    exact ⟨x, rfl⟩

/-- Restore the explicit integer bit of an implicit-bit encoding with the
same precision and bias. This auxiliary format is only used in the proof. -/
private def implicit80 : Interchange := ⟨15, 63, by decide, by decide⟩

private theorem explicit_finite (a : Binary implicit80) {s : Bool} {m : ℚ}
    (h : a.datum = .fin s m) : ∃ x : Supported80, x.raw.datum = .fin s m := by
  let b := a.fields
  have he : b.exp < 2 ^ 15 := Nat.mod_lt _ (by positivity)
  have hf : b.frac < 2 ^ 63 := Nat.mod_lt _ (by positivity)
  change implicit80.decode b = _ at h
  have hm : b.exp ≠ 0x7FFF := by
    intro heq
    have : b.exp = implicit80.expMax := heq
    rw [Interchange.decode, ite_eq_left this] at h
    split at h <;> contradiction
  let n := if b.exp = 0 then b.frac else 2 ^ 63 + b.frac
  have hn : n < 2 ^ 64 := by unfold n; split <;> omega
  let x := X87Extended80.pack b.sign b.exp n
  have xe : x.exponent = b.exp := by simp only [x, X87Extended80.exponent_pack, Nat.mod_eq_of_lt he]
  have xn : x.significand.toNat = n := by simp only [x, X87Extended80.significand_pack, Nat.mod_eq_of_lt hn]
  have xj : x.integerBit = decide (x.exponent ≠ 0) := by
    rw [x.integerBit_eq, xe, xn]
    by_cases hz : b.exp = 0 <;> simp [n, hz]
    exact hf
  have hv : x.canonical? ≠ none := by rw [x.canonical?_eq_some_self_iff.mpr xj]; simp
  have hc : x.classify = .zero ∨ x.classify = .denormal ∨
      x.classify = .pseudoDenormal ∨ x.classify = .normal := by
    by_cases hz : x.exponent = 0
    · rw [x.classify_exp_zero hz]
      split_ifs <;> simp
    · rw [x.classify_exp_mid hz (xe ▸ hm), xj]
      simp [hz]
  refine ⟨⟨x, hv⟩, ?_⟩
  change x.datum = _
  rw [← h, x.datum_finite hc, xe, xn, show x.sign = b.sign from X87Extended80.sign_pack ..,
    Interchange.decode, ite_eq_right (show b.exp ≠ implicit80.expMax from hm)]
  by_cases hz : b.exp = 0
  · simp only [hz, n, ite_true]
    rfl
  · have hmax : max b.exp 1 = b.exp := max_eq_left (by omega)
    have hexp : (b.exp : ℤ) - 16446 = (b.exp : ℤ) - 1 + implicit80.fmt.qmin := by
      change _ = (b.exp : ℤ) - 1 + (-16445)
      omega
    simp only [n, ite_eq_right hz, hmax, hexp]
    rfl

theorem extended_lawful : LawfulFormat Supported80 where
  contains a r h := by
    obtain ⟨s, m, hd, he⟩ := (datum_finite_iff a.raw.datum r).mp h
    exact ⟨_, he.symm, extended_grid hd⟩
  realizes q h := by
    have hd := (binary_exact (F := implicit80) .nearestTiesToEven h).1
    obtain ⟨x, hx⟩ := explicit_finite _ hd
    exact ⟨x, by change toValue x.raw.datum = _; rw [hx, toValue_fin, sign_abs]⟩

end Silmaril.Proofs.Numeric.Approx.Formats
