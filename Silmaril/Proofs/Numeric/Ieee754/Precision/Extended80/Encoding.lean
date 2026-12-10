module

public import Silmaril.Numeric.Ieee754.X87Extended80.Thms
public import Silmaril.Numeric.Exact.Thms
public import Silmaril.Numeric.Ieee754.Precision.Thms
import Silmaril.Numeric.Ieee754.Std.EncodingCorrect

public section

namespace Silmaril.Proofs.Numeric.Ieee754.Precision.Extended80

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std
open Silmaril.Numeric.Ieee754.X87Extended80

private theorem pack_finite (s : Bool) {e n : ℕ} (he : e < 32767) (hn : n < 2 ^ 64)
    (hj : 2 ^ 63 ≤ n ↔ e ≠ 0) :
    let a := pack s e n
    a.fields = ⟨s, e, n⟩ ∧ a.canonical? = some a ∧
      a.datum = .fin s ((n : ℚ) * 2 ^ ((max e 1 : ℕ) - (16446 : ℤ))) := by
  let a := pack s e n
  have he' : a.exponent = e := by simp only [a, exponent_pack]; omega
  have hn' : a.significand.toNat = n := by simp only [a, significand_pack, Nat.mod_eq_of_lt hn]
  have hs : a.sign = s := sign_pack s e n
  have hj' : a.integerBit = decide (a.exponent ≠ 0) := by
    simp only [integerBit_eq, hn', hj, he']
  refine ⟨fields_ofFields ⟨s, e, n⟩ (by change e < 2 ^ 15; omega) hn,
    (canonical?_eq_some_self_iff a).mpr hj', ?_⟩
  have hc : a.classify = .zero ∨ a.classify = .denormal ∨
      a.classify = .pseudoDenormal ∨ a.classify = .normal := by
    by_cases hz : a.exponent = 0
    · rw [classify_exp_zero a hz]
      split_ifs <;> simp
    · rw [classify_exp_mid a hz (by omega), hj']
      simp [hz]
  simpa only [hs, he', hn'] using datum_finite a hc

theorem encode_finite (s : Bool) {r : ℚ} (hr : BinFormat.x87Extended.grid.Rep r)
    (hm : r ≤ BinFormat.x87Extended.maxFinite) :
    let b := X87.encode (.fin s r)
    let a := ofFields b
    a.fields = b ∧ a.canonical? = some a ∧ a.datum = .fin s r := by
  rcases (Grid.rep_nonneg hr).eq_or_lt with rfl | hp
  · simpa only [X87.encode, ↓reduceIte, ofFields, Nat.cast_zero, zero_mul] using
      pack_finite s (e := 0) (n := 0) (by decide) (by decide) (by decide)
  let g := BinFormat.x87Extended.grid
  let q := g.qexp r
  let n := ⌊r / 2 ^ q⌋₊
  have hq : q = max (Int.log 2 r - 63) (-16445) := rfl
  have hn : n < 2 ^ 64 := g.floor_lt hp
  have hrn : r = (n : ℚ) * 2 ^ q := Interchange.rep_eq_floor_mul hr hp
  have henc : X87.encode (.fin s r) =
      if n < 2 ^ 63 then ⟨s, 0, n⟩ else ⟨s, (q + 16446).toNat, n⟩ := by
    rw [X87.encode, ite_eq_right hp.ne', g.qexpQ_eq hp]
    simp only [X87.jBit, add_assoc]
    rfl
  rw [henc]
  split_ifs with hsub
  · -- Without the explicit integer bit, the quantum must be clamped.
    have hmin : q = -16445 := by
      by_contra h
      have he : Int.log 2 r = 63 + q := by omega
      have hl := Grid.two_zpow_log_le hp
      rw [he, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), hrn] at hl
      have hge := le_of_mul_le_mul_right hl (zpow_pos (by norm_num : (0 : ℚ) < 2) q)
      have : 2 ^ 63 ≤ n := by exact_mod_cast hge
      omega
    have h := pack_finite s (e := 0) (by decide) hn (by omega)
    change _ ∧ _ ∧ (pack s 0 n).datum = _
    refine ⟨h.1, h.2.1, ?_⟩
    rw [h.2.2, hrn, hmin]
    rfl
  · -- The largest finite value is strictly below the next binade.
    have hlt : r < (2 : ℚ) ^ (16384 : ℤ) := hm.trans_lt (by decide +kernel)
    have hlog : Int.log 2 r < 16384 :=
      (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) hp).mp hlt
    let e := (q + 16446).toNat
    have he : 0 < e ∧ e < 32767 := by unfold e; omega
    have h := pack_finite s he.2 hn (by omega)
    change _ ∧ _ ∧ (pack s e n).datum = _
    refine ⟨h.1, h.2.1, ?_⟩
    have hval : (max e 1 : ℕ) - (16446 : ℤ) = q := by unfold e; omega
    rw [h.2.2, hval, ← hrn]

private theorem finite_fields {a : X87Extended80} {s : Bool} {r : ℚ}
    (h : a.datum = .fin s r) :
    a.exponent < 32767 ∧ s = a.sign ∧
      r = (a.significand.toNat : ℚ) * 2 ^ ((max a.exponent 1 : ℕ) - (16446 : ℤ)) := by
  have hc : a.classify = .zero ∨ a.classify = .denormal ∨
      a.classify = .pseudoDenormal ∨ a.classify = .normal := by
    unfold X87Extended80.classify
    cases hcls : X87.classify a.fields <;> simp [datum, X87.decode, hcls] at h ⊢
  have he : a.exponent ≠ 32767 := by
    intro he
    rw [classify_exp_max a he] at hc
    split_ifs at hc <;> simp at hc
  have := exponent_lt a
  exact ⟨by omega, Datum.fin.inj (h.symm.trans (datum_finite a hc))⟩

theorem datum_rep {a : X87Extended80} {s : Bool} {r : ℚ}
    (h : a.datum = .fin s r) :
    BinFormat.x87Extended.grid.Rep r ∧ r ≤ BinFormat.x87Extended.maxFinite := by
  obtain ⟨he, -, rfl⟩ := finite_fields h
  have hn : a.significand.toNat < 2 ^ 64 := BitVec.isLt _
  constructor
  · refine ⟨_, _, hn, ?_, rfl⟩
    simp only [Grid.Admits, BinFormat.grid, Option.mem_def, Option.some.injEq]
    intro l hl
    subst l
    change -16445 ≤ (max a.exponent 1 : ℕ) - (16446 : ℤ)
    omega
  · change _ ≤ ((2 : ℚ) ^ (64 : ℕ) - 1) * 2 ^ (16320 : ℤ)
    have hle : (a.significand.toNat : ℚ) + 1 ≤ 2 ^ (64 : ℕ) := by
      exact_mod_cast Nat.succ_le_of_lt hn
    exact mul_le_mul (le_sub_iff_add_le.mpr hle)
      (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity) (by norm_num)

theorem datum_dyadic {a : X87Extended80} {s : Bool} {r : ℚ}
    (h : a.datum = .fin s r) :
    let m : ℤ := a.significand.toNat
    let d := Silmaril.Numeric.Exact.Dyadic.ofScaled (if a.sign then -m else m)
      ((max a.exponent 1 : ℕ) - (16446 : ℤ))
    d.toRat = Std.signed s r := by
  obtain ⟨-, rfl, rfl⟩ := finite_fields h
  cases a.sign <;> simp [Std.signed, Silmaril.Numeric.Exact.Dyadic.toRat_ofScaled]

theorem encode_roundSpec {x : ℚ} {s : Bool} {tin : TininessDetection} {mode : RoundingMode}
    {res : Datum} {fl : Flags} (h : RoundSpec .x87Extended tin mode s x res fl) :
    let b := X87.encode res
    let a := ofFields b
    a.fields = b ∧ a.canonical? = some a ∧ a.datum = res := by
  obtain ⟨r, _, hr, -, rfl, -⟩ := h
  split_ifs with hov
  · have hi : let b := X87.encode (.inf s)
        let a := ofFields b
        a.fields = b ∧ a.canonical? = some a ∧ a.datum = .inf s := by
      cases s <;> decide +kernel
    have hf := encode_finite s BinFormat.x87Extended.rep_maxFinite le_rfl
    have hh : overflowResult .x87Extended mode s = .inf s ∨
        overflowResult .x87Extended mode s = .fin s BinFormat.x87Extended.maxFinite := by
      cases mode <;> cases s <;> simp [overflowResult]
    rcases hh with hh | hh
    · rw [hh]; exact hi
    · rw [hh]; exact hf
  · exact encode_finite s (Grid.rep_of_cast hr.rep) (le_of_not_gt hov)

end Silmaril.Proofs.Numeric.Ieee754.Precision.Extended80
