module

public import Silmaril.Numeric.Superaccumulator.Defs

/-! # From interchange fields to the least-quantum lattice -/

public section

namespace Silmaril.Proofs.Numeric.Superaccumulator

open Silmaril.Numeric.Superaccumulator Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std

variable {F : Interchange}

theorem quantum_pos (F : Interchange) (k : Kind) : 0 < quantum F k := by
  cases k <;> unfold quantum <;> positivity

theorem termBits_exponent (F : Interchange) :
    F.fmt.qmin + (termBits F .sum : ℤ) = (F.fmt.emax : ℤ) + 1 := by
  have he : 2 ^ F.w = 2 ^ (F.w - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ F.w from F.hw.trans' (by decide))]
  have := F.two_le_pow
  simp only [termBits, maxShift, Interchange.expMax, BinFormat.qmin, BinFormat.emin,
    Interchange.fmt, he]
  omega

theorem shift_le (a : Binary F) : shift a ≤ maxShift F := by
  have he : a.fields.exp < 2 ^ F.w := Nat.mod_lt _ (by positivity)
  unfold shift maxShift Interchange.expMax
  split <;> omega

theorem significand_lt (a : Binary F) : |significand a| < (2 : ℤ) ^ (F.t + 1) := by
  have hf : a.fields.frac < 2 ^ F.t := Nat.mod_lt _ (by positivity)
  let m := if a.fields.exp = 0 then a.fields.frac else 2 ^ F.t + a.fields.frac
  have hm : m < 2 ^ (F.t + 1) := by
    rw [pow_succ]
    unfold m
    split <;> omega
  have hm' : (m : ℤ) < 2 ^ (F.t + 1) := by exact_mod_cast hm
  change |if _ then 0 else if a.fields.sign then -(m : ℤ) else (m : ℤ)| < _
  split
  · simp
  · split <;> simpa using hm'

theorem dotTerm_eq (a b : Binary F) : dotTerm a b = scalarTerm a * scalarTerm b := by
  unfold dotTerm scalarTerm
  rw [pow_add]
  ac_rfl

theorem scalarTerm_lt (a : Binary F) : |scalarTerm a| < (2 : ℤ) ^ termBits F .sum := by
  rw [scalarTerm, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ shift a),
    termBits, pow_add]
  calc
    _ < 2 ^ (F.t + 1) * 2 ^ shift a :=
      mul_lt_mul_of_pos_right (significand_lt a) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (shift_le a))
      (by positivity)

theorem dotTerm_lt (a b : Binary F) : |dotTerm a b| < (2 : ℤ) ^ termBits F .dot := by
  rw [dotTerm_eq, abs_mul]
  change _ < 2 ^ (2 * termBits F .sum)
  rw [two_mul, pow_add]
  calc
    _ ≤ 2 ^ termBits F .sum * |scalarTerm b| :=
      mul_le_mul_of_nonneg_right (scalarTerm_lt a).le (abs_nonneg _)
    _ < _ := mul_lt_mul_of_pos_left (scalarTerm_lt b) (by positivity)

private theorem finite_fields (a : Binary F) (h : a.fields.exp ≠ F.expMax) :
    ∃ m, a.datum = .fin a.fields.sign m := by
  simp only [Binary.datum, Interchange.decode, h, ↓reduceIte]
  split <;> exact ⟨_, rfl⟩

theorem scalarSummary_eq (a : Binary F) : scalarSummary a = Summary.ofExact (scalarSpec a) := by
  unfold scalarSummary scalarSpec
  split
  · rfl
  · rename_i h
    obtain ⟨m, hm⟩ := finite_fields a h
    rw [hm]
    rfl

theorem dotSummary_eq (a b : Binary F) :
    dotSummary a b = Summary.ofExact (productSpec (a, b)) := by
  unfold dotSummary productSpec
  split
  · rfl
  · rename_i h
    obtain ⟨m, hm⟩ := finite_fields a (fun ha => h (.inl ha))
    obtain ⟨n, hn⟩ := finite_fields b (fun hb => h (.inr hb))
    change _ = Summary.ofExact (exactMul a.datum b.datum)
    rw [hm, hn]
    rfl

theorem scalarTerm_spec (a : Binary F) :
    (scalarTerm a : ℚ) * quantum F .sum = finitePart (scalarSpec a) := by
  unfold scalarTerm significand shift quantum scalarSpec Binary.datum Interchange.decode
  dsimp only
  by_cases hs : a.fields.exp = F.expMax
  · simp only [hs, ↓reduceIte, zero_mul, Int.cast_zero]
    split <;> rfl
  simp only [hs, ↓reduceIte]
  by_cases hz : a.fields.exp = 0
  · simp only [hz, ↓reduceIte, Nat.zero_sub, pow_zero, mul_one]
    change _ = Std.signed a.fields.sign _
    cases a.fields.sign <;> simp [Std.signed]
  simp only [hz, ↓reduceIte]
  change _ = Std.signed a.fields.sign _
  have he : (a.fields.exp : ℤ) - 1 = (↑(a.fields.exp - 1) : ℤ) := by omega
  rw [he, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]
  cases a.fields.sign <;> simp [Std.signed, mul_assoc, -neg_add_rev]

private theorem finitePart_mul (x y : Datum) :
    finitePart (exactMul x y) = finitePart (exactConvert x) * finitePart (exactConvert y) := by
  cases x <;> cases y <;>
    simp [exactMul, exactConvert, nanOutcome, Datum.isNaN, finitePart]
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · rename_i a m b n
    cases a <;> cases b <;> simp [Std.signed]

theorem dotTerm_spec (a b : Binary F) :
    (dotTerm a b : ℚ) * quantum F .dot = finitePart (productSpec (a, b)) := by
  change _ = finitePart (exactMul a.datum b.datum)
  rw [finitePart_mul]
  change _ = finitePart (scalarSpec a) * finitePart (scalarSpec b)
  rw [← scalarTerm_spec, ← scalarTerm_spec, dotTerm_eq, Int.cast_mul]
  unfold quantum
  rw [pow_two]
  ac_rfl

end Silmaril.Proofs.Numeric.Superaccumulator
