module

public import Silmaril.Proofs.Numeric.EFT.Product.Packed

/-! A binary64 product has at most 106 significant bits. The rounding
residual fits in 53 bits provided the product respects the subnormal quantum. -/

public section

namespace Silmaril.Proofs.Numeric.EFT.Product

open Silmaril.Numeric.EFT.Product Silmaril.Numeric.Ieee754
open Silmaril.Numeric.Ieee754.Std DoubleDouble

local notation "fmt" => Interchange.binary64.fmt

private theorem fields_neg (a : Binary64) :
    (-a).fields = { a.fields with sign := !a.fields.sign } := by
  have hn : (-a).bits.toNat = a.bits.toNat ^^^ 2 ^ 63 := by
    change (a.bits ^^^ BitVec.ofNat _ (2 ^ 63)).toNat = _
    rw [BitVec.toNat_xor, BitVec.toNat_ofNat]
    rfl
  simp only [Binary.fields, hn]
  change Fields.mk ((a.bits.toNat ^^^ 2 ^ 63).testBit 63)
    ((a.bits.toNat ^^^ 2 ^ 63) / 2 ^ 52 % 2 ^ 11) ((a.bits.toNat ^^^ 2 ^ 63) % 2 ^ 52) =
    ⟨!(a.bits.toNat.testBit 63), a.bits.toNat / 2 ^ 52 % 2 ^ 11, a.bits.toNat % 2 ^ 52⟩
  rw [Nat.testBit_xor, Nat.testBit_two_pow_self, Nat.xor_div_two_pow,
    Nat.xor_mod_two_pow, Nat.xor_mod_two_pow]
  simp

private theorem datum_neg (a : Binary64) : (-a).datum = a.datum.neg := by
  simp only [Binary.datum, fields_neg, Interchange.decode]
  split_ifs <;> rfl

variable {a b : Binary64} {x y : ℚ}

private theorem value_rep (ha : value? a = some x) : (fmt).grid.Rep |x| := by
  obtain ⟨s, m, hs, hm, rfl⟩ := finite ha
  rw [abs_signed s hm]
  exact (Precision.datum_finite hs).1

private theorem word_multiple (ha : value? a = some x) : Multiple (-1074) x := by
  obtain ⟨m, e, _, he, hv⟩ := value_rep ha
  exact multiple_abs.mp (finer ⟨m, hv⟩ (he _ (by rfl)))

theorem pair_multiple {z : DoubleDouble} (hz : z.toRat? = some x) : Multiple (-1074) x := by
  unfold toRat? at hz
  cases hh : value? z.hi <;> cases hl : value? z.lo <;> simp [hh, hl] at hz
  obtain ⟨m, hm⟩ := word_multiple hh
  obtain ⟨n, hn⟩ := word_multiple hl
  exact ⟨m + n, by rw [← hz, hm, hn, Int.cast_add, add_mul]⟩

/-- A proof grid only. No widening or extra rounding occurs in the implementation. -/
private def wide : BinFormat := { prec := 106, emax := 2048 }

private theorem residual_rep {q p : ℚ} (hq : wide.grid.Rep |q|)
    (hm : Multiple (-1074) q) (hr : Rounded q p) : (fmt).grid.Rep |q - p| := by
  obtain ⟨n, d, hn, _, hv⟩ := hq
  let e := max d (-1074)
  have he : -1074 ≤ e := le_max_right _ _
  have mq : Multiple e q := by
    rcases le_total d (-1074) with h | h
    · simpa [e, max_eq_right h] using hm
    · rw [show e = d by exact max_eq_left h]
      exact multiple_abs.mp ⟨n, hv⟩
  have hu : |q| ≤ Q (e + 106) := by
    change n < 2 ^ 106 at hn
    have hn' : (n : ℚ) ≤ 2 ^ (106 : ℕ) := by exact_mod_cast hn.le
    rw [hv, Qadd, mul_comm (Q e)]
    exact mul_le_mul hn' (Qmono (le_max_left _ _)) (Qpos _).le (Qpos _).le
  by_cases hb : |q| ≤ Q (e + 53)
  · rw [hr.exact (rep mq he hb), sub_self, abs_zero]
    exact (fmt).grid.rep_zero
  · have mp := hr.align he ((Qmono (by omega : e + 52 ≤ e + 53)).trans (le_of_not_ge hb))
    apply rep (multiple_sub mq mp) he
    have h := hr.bound (e := e + 53) (by omega)
      (by rwa [show e + 53 + 53 = e + 106 by omega])
    rw [abs_sub_comm]
    exact h.trans (Qmono (by omega))

private theorem fma_exact {c : Binary64} {p : ℚ}
    (ha : value? a = some x) (hb : value? b = some y) (hc : value? c = some p)
    (hm : |x * y - p| ≤ (fmt).maxFinite) (hr : (fmt).grid.Rep |x * y - p|) :
    value? (Binary.fma a b (-c)) = some (x * y - p) := by
  obtain ⟨s, m, hs, _, rfl⟩ := finite ha
  obtain ⟨t, n, ht, _, rfl⟩ := finite hb
  obtain ⟨u, k, hu, _, rfl⟩ := finite hc
  unfold Binary.fma Binary.fmaWith
  rw [datum_neg, hs, ht, hu]
  have hn : Std.signed (!u) k = -Std.signed u k := by cases u <;> simp [Std.signed]
  change value? (Binary.deliver _ .nearestTiesToEven (ofSigned
    (Std.signed (s ^^ t) (m * n) + Std.signed (!u) k)
    (sumZeroSign .nearestTiesToEven (s ^^ t) (!u)))).value = _
  rw [signed_mul, hn, ← sub_eq_add_neg]
  obtain ⟨r, hv, h⟩ := deliver_signed _ (sumZeroSign .nearestTiesToEven (s ^^ t) (!u)) hm
  rwa [h.exact hr] at hv

theorem twoProdFma_exact (ha : value? a = some x) (hb : value? b = some y)
    (hm : |x * y| ≤ (fmt).maxFinite) (hl : Multiple (-1074) (x * y)) :
    ∃ p, value? (twoProdFma a b).hi = some p ∧
      value? (twoProdFma a b).lo = some (x * y - p) ∧
      (twoProdFma a b).toRat? = some (x * y) := by
  obtain ⟨p, hp, rp⟩ := mul_round ha hb hm
  have hq : wide.grid.Rep |x * y| := by
    rw [abs_mul]
    exact Precision.product_rep (a := fmt) (b := fmt) (w := wide)
      (by decide) (by decide) (value_rep ha) (value_rep hb)
  have hmax : |x * y - p| ≤ (fmt).maxFinite := by
    rw [abs_sub_comm, rp.dist]
    obtain ⟨_, hr⟩ := rp.mag
    exact (Precision.nearest_le hr (fmt).grid.rep_zero).trans (by simpa using hm)
  have hf := fma_exact ha hb hp hmax (residual_rep hq hl rp)
  exact ⟨p, hp, hf, by simp [twoProdFma, toRat?, hp, hf]⟩

end Silmaril.Proofs.Numeric.EFT.Product
