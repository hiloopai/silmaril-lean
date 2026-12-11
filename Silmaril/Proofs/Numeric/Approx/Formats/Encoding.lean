module

public import Silmaril.Numeric.Approx.Formats.Defs
import Silmaril.Numeric.Ieee754.Std.EncodingCorrect
import Silmaril.Numeric.Ieee754.Precision.Thms
import Silmaril.Numeric.Ieee754.Thms
import Silmaril.Numeric.Ieee754.Decimal.Thms
import Silmaril.Proofs.Numeric.Approx.Formats.Grid
import Silmaril.Numeric.Ieee754.X87Extended80.Thms

public section

namespace Silmaril.Proofs.Numeric.Approx.Formats

open Silmaril.Numeric.Approx.Formats
open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std

theorem abs_signed (s : Bool) {m : ℚ} (hm : 0 ≤ m) : |Std.signed s m| = m := by
  cases s <;> simp [Std.signed, abs_of_nonneg hm]

theorem sign_abs (q : ℚ) : Std.signed (decide (q < 0)) |q| = q := by
  rcases lt_or_ge q 0 with h | h
  · simp [Std.signed, h, abs_of_neg h]
  · simp [Std.signed, not_lt.mpr h, abs_of_nonneg h]

theorem binary_grid {F : Interchange} {a : Binary F} {s : Bool} {m : ℚ}
    (h : a.datum = .fin s m) : (Floating.binary F.fmt).Contains (Std.signed s m) := by
  have hf : a.fields.frac < 2 ^ F.t := Nat.mod_lt _ (by positivity)
  have he : a.fields.exp < 2 ^ F.w := Nat.mod_lt _ (by positivity)
  unfold Floating.Contains
  rw [abs_signed s (F.encoding.decode_nonneg _ _ _ h)]
  unfold Binary.datum Interchange.decode at h
  split_ifs at h with hi hz
  · obtain ⟨-, rfl⟩ := Datum.fin.inj h
    refine ⟨_, _, ?_, le_rfl, ?_, rfl⟩
    · change a.fields.frac < 2 ^ (F.t + 1)
      rw [pow_succ]
      omega
    · exact sub_le_sub_right (Floating.binary F.fmt).ordered _
  · obtain ⟨-, rfl⟩ := Datum.fin.inj h
    refine ⟨_, _, ?_, ?_, ?_, rfl⟩
    · change 2 ^ F.t + a.fields.frac < 2 ^ (F.t + 1)
      rw [pow_succ]
      omega
    · change F.fmt.qmin ≤ _
      omega
    · have hw := F.two_pow_w
      have hemax : F.fmt.emax = 2 ^ (F.w - 1) - 1 := rfl
      change a.fields.exp ≠ 2 ^ F.w - 1 at hi
      change _ ≤ (F.fmt.emax : ℤ) - ((F.fmt.prec : ℤ) - 1)
      unfold BinFormat.qmin BinFormat.emin
      omega

theorem extended_grid {a : X87Extended80} {s : Bool} {m : ℚ}
    (h : a.datum = .fin s m) : (Floating.binary .x87Extended).Contains (Std.signed s m) := by
  have hc : a.classify = .zero ∨ a.classify = .denormal ∨
      a.classify = .pseudoDenormal ∨ a.classify = .normal := by
    unfold X87Extended80.datum X87.decode at h
    unfold X87Extended80.classify
    cases hh : X87.classify a.fields <;> simp [hh] at h ⊢
  have he : a.exponent ≠ 0x7FFF := by
    intro he
    rw [a.classify_exp_max he] at hc
    split_ifs at hc <;> simp at hc
  have he' := a.exponent_lt
  rw [a.datum_finite hc] at h
  obtain ⟨-, rfl⟩ := Datum.fin.inj h
  refine ⟨a.significand.toNat, (max a.exponent 1 : Nat) - (16446 : Int), ?_, ?_, ?_, ?_⟩
  · exact a.significand.toBitVec.isLt
  · change -16445 ≤ _
    omega
  · change _ ≤ 16320
    omega
  · exact abs_signed s (by positivity)

theorem binary_maxFinite (f : BinFormat) : (Floating.binary f).maxFinite = f.maxFinite := by
  simp [Floating.maxFinite, Floating.limit, Floating.quantum, Floating.qmax, Floating.binary,
    BinFormat.maxFinite, Nat.cast_sub Nat.one_le_two_pow]

theorem binary_exact {F : Interchange} (mode : RoundingMode) {q : ℚ}
    (h : (Floating.binary F.fmt).Contains q) :
    (Binary.ofRatWith (F := F) mode q).value.datum = .fin (decide (q < 0)) |q| ∧
      (Binary.ofRatWith (F := F) mode q).flags = {} := by
  have hm := magnitude_le h
  rw [binary_maxFinite] at hm
  obtain ⟨n, e, hn, he, -, hq⟩ := h
  have hr : F.fmt.grid.Rep |q| :=
    ⟨n, e, hn, by simpa [Grid.Admits, BinFormat.grid] using (show F.fmt.qmin ≤ e from he), hq⟩
  have hs := roundQ_spec F.fmt .afterRounding mode (decide (q < 0)) (abs_nonneg q)
  rw [Precision.roundQ_exact hr hm] at hs
  exact (Binary.ofRatWith_spec mode q).unique hs

theorem decimal_contains {F : DecimalFormat} {q : ℚ} :
    (Floating.decimal F).Contains q ↔ ∃ n : Decimal.Number, F.Fits n ∧ n.value = |q| := by
  have hl : (Floating.decimal F).qmin = F.qmin := by cases F <;> rfl
  have hu : (Floating.decimal F).qmax = F.qmax := by cases F <;> rfl
  unfold Floating.Contains
  rw [hl, hu]
  constructor
  · rintro ⟨n, e, hn, h₁, h₂, hv⟩
    exact ⟨⟨n, e⟩, ⟨⟨hn, h₁⟩, h₂⟩, hv.symm⟩
  · rintro ⟨n, ⟨⟨hn, h₁⟩, h₂⟩, hv⟩
    exact ⟨n.coefficient, n.exponent, hn, h₁, h₂, hv.symm⟩

end Silmaril.Proofs.Numeric.Approx.Formats
