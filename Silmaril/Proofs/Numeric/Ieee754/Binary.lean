module

public import Silmaril.Numeric.Ieee754.Defs
public import Silmaril.Numeric.Ieee754.Std.NaN
import Silmaril.Numeric.Ieee754.Std.EncodingCorrect

/-! Packing the fields delivered by the standard core into a fixed-width word. -/

public section

namespace Silmaril.Proofs.Numeric.Ieee754.Binary

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std

variable (F : Interchange)

theorem fields_pack (b : Fields) (he : b.exp < 2 ^ F.w) (hf : b.frac < 2 ^ F.t) :
    (⟨BitVec.ofNat _ (b.toNat F.encoding)⟩ : Binary F).fields = b := by
  obtain ⟨s, e, f⟩ := b
  change e < 2 ^ F.w at he
  change f < 2 ^ F.t at hf
  let hi := (if s then 2 ^ F.w else 0) + e
  have hp : Fields.toNat F.encoding ⟨s, e, f⟩ = 2 ^ F.t * hi + f := by
    cases s <;> simp [Fields.toNat, Interchange.encoding, hi, pow_add, add_mul, mul_comm]
  have hwidth : 2 ^ F.t * hi + f < 2 ^ (F.w + F.t + 1) := by
    have hhi : hi + 1 ≤ 2 ^ F.w * 2 := by unfold hi; split <;> omega
    calc
      _ < 2 ^ F.t * (hi + 1) := by rw [mul_add _ hi 1, mul_one]; omega
      _ ≤ 2 ^ F.t * (2 ^ F.w * 2) := Nat.mul_le_mul_left _ hhi
      _ = _ := by rw [pow_succ, pow_add]; ac_rfl
  simp only [Binary.fields, hp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwidth]
  simp only [Fields.ofNat, Interchange.encoding, Nat.testBit_eq_decide_div_mod_eq]
  rw [Nat.add_comm F.w F.t, pow_add, ← Nat.div_div_eq_div_mul,
    Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hf, add_zero,
    Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hf]
  cases s <;> simp [hi, Nat.add_div_left, Nat.mod_eq_of_lt he, Nat.div_eq_of_lt he]

theorem ofFields_fields (x : Binary F) : Binary.ofFields F x.fields = x := by
  let n := x.bits.toNat
  have h : n / 2 ^ (F.w + F.t) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← pow_succ]
    exact x.bits.isLt
  have hs : (if n.testBit (F.w + F.t) then 2 ^ (F.w + F.t) else 0) =
      n / 2 ^ (F.w + F.t) * 2 ^ (F.w + F.t) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    generalize n / 2 ^ (F.w + F.t) = q at h ⊢
    have : q = 0 ∨ q = 1 := by omega
    rcases this with rfl | rfl <;> simp
  have hp : x.fields.toNat F.encoding = n := by
    change (if n.testBit (F.w + F.t) then 2 ^ (F.w + F.t) else 0) +
      (n / 2 ^ F.t % 2 ^ F.w) * 2 ^ F.t + n % 2 ^ F.t = n
    rw [hs, pow_add, Nat.mul_comm (2 ^ F.w), ← Nat.div_div_eq_div_mul,
      Nat.mul_comm (2 ^ F.t) (2 ^ F.w), ← Nat.mul_assoc, ← Nat.add_mul,
      Nat.div_add_mod', Nat.div_add_mod']
  simp [Binary.ofFields, hp, n]

theorem fields_neg (x : Binary F) : (-x).fields = { x.fields with sign := !x.fields.sign } := by
  have hm : 2 ^ (F.w + F.t) < 2 ^ (F.w + F.t + 1) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  change Fields.ofNat _ (x.bits ^^^ BitVec.ofNat _ (2 ^ (F.w + F.t))).toNat = _
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm,
    Binary.fields, Fields.ofNat, Interchange.encoding, Fields.mk.injEq]
  refine ⟨by simp [Nat.testBit_two_pow_self], ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < F.w
    · simp [Nat.testBit_div_two_pow, hi, Nat.testBit_two_pow_of_ne (by omega : F.w + F.t ≠ i + F.t)]
    · simp [hi]
  · apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < F.t
    · simp [hi, Nat.testBit_two_pow_of_ne (by omega : F.w + F.t ≠ i)]
    · simp [hi]

private def Fits (d : Datum) : Prop :=
  (F.encode d).exp < 2 ^ F.w ∧ (F.encode d).frac < 2 ^ F.t ∧ F.decode (F.encode d) = d

private theorem fits_inf (s : Bool) : Fits F (.inf s) := by
  simp [Fits, Interchange.encode, Interchange.decode, Interchange.expMax]

private theorem fits_nan : Fits F (.nan false) := by
  have h : 2 ^ (F.t - 1) < 2 ^ F.t := Nat.pow_lt_pow_right (by decide) (by have := F.ht; omega)
  simp [Fits, Interchange.encode, Interchange.decode, Interchange.expMax, h,
    Nat.testBit_two_pow_self]

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

private theorem fits_delivered {mode : RoundingMode} {e : Exact K} {res : Datum} {fl : Flags}
    (h : Deliver F.fmt .afterRounding mode e res fl) : Fits F res := by
  cases e with
  | nan _ => rw [h.1]; exact fits_nan F
  | inf _ _ => rw [h.1]; exact fits_inf F _
  | num neg x =>
    obtain ⟨r, _, hr, _, rfl, _⟩ := h
    split_ifs with hov
    · unfold overflowResult
      cases mode <;> split_ifs <;> first
        | exact fits_inf F _
        | exact F.encode_fin_spec _ F.fmt.rep_maxFinite le_rfl
    · exact F.encode_fin_spec _ (Grid.rep_of_cast hr.rep) (not_lt.mp hov)

theorem fields_deliver (mode : RoundingMode) (e : Exact ℚ) :
    (Binary.deliver F mode e).value.fields = F.encode (deliverQ F.fmt .afterRounding mode e).1 := by
  have h := fits_delivered F (deliverQ_spec F.fmt .afterRounding mode e)
  exact fields_pack F _ h.1 h.2.1

private theorem packed_spec {mode : RoundingMode} {e : Exact K} {d : Datum} {fl : Flags}
    (hd : Deliver F.fmt .afterRounding mode e d fl) :
    Deliver F.fmt .afterRounding mode e (Binary.ofFields F (F.encode d)).datum fl := by
  obtain ⟨he, hf, hdec⟩ := fits_delivered F hd
  rw [Binary.datum, Binary.ofFields, fields_pack F _ he hf, hdec]
  exact hd

theorem deliver_spec (mode : RoundingMode) (e : Exact ℚ) :
    Deliver F.fmt .afterRounding mode e (Binary.deliver F mode e).value.datum
      (Binary.deliver F mode e).flags :=
  packed_spec F (deliverQ_spec F.fmt .afterRounding mode e)

private theorem sqrt_delivered {G : Interchange} (mode : RoundingMode) (x : Binary G) :
    Deliver F.fmt .afterRounding mode (exactSqrt x.datum)
      (sqrtQ F.fmt .afterRounding mode x.datum).1 (sqrtQ F.fmt .afterRounding mode x.datum).2 :=
  sqrtQ_spec _ _ _ _ (G.encoding.decode_nonneg x.fields)

theorem sqrtTo_spec {G : Interchange} (mode : RoundingMode) (x : Binary G) :
    Deliver F.fmt .afterRounding mode (exactSqrt x.datum)
      (Binary.sqrtTo F x mode).value.datum (Binary.sqrtTo F x mode).flags :=
  packed_spec F (sqrt_delivered F mode x)

/-- For the positive canonical policy, encoding the delivered datum also gives
the prescribed fields in the NaN branch. Uniqueness works over both ℚ and ℝ. -/
private theorem packed_opSpec_iff {mode : RoundingMode} {e : Exact K} {d : Datum} {f : Flags}
    (hd : Deliver F.fmt .afterRounding mode e d f) (ins : List Fields) (out : Fields) (fl : Flags) :
    OpSpec F.encoding (NaNSpec.ofFun (fun _ => F.encoding.defaultNaN false))
      .afterRounding mode ins e out fl ↔
      ((Binary.ofFields F (F.encode d)).fields, f) = (out, fl) := by
  obtain ⟨he, hf, _⟩ := fits_delivered F hd
  rw [Binary.ofFields, fields_pack F _ he hf, Prod.mk.injEq]
  have hnan : d.isNaN = true → F.encode d = F.encoding.defaultNaN false := by
    cases d <;> simp [Datum.isNaN, Interchange.encode, Interchange.encoding]
  constructor
  · rintro ⟨d', hd', hn, hout⟩
    obtain ⟨rfl, rfl⟩ := hd.unique hd'
    cases h : d.isNaN
    · exact ⟨(hout h).symm, rfl⟩
    · exact ⟨(hnan h).trans (hn h).symm, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨d, hd, hnan, fun _ => rfl⟩

theorem deliver_opSpec_iff (mode : RoundingMode) (ins : List Fields) (e : Exact ℚ)
    (out : Fields) (fl : Flags) :
    OpSpec F.encoding (NaNSpec.ofFun (fun _ => F.encoding.defaultNaN false))
      .afterRounding mode ins e out fl ↔
      ((Binary.deliver F mode e).value.fields, (Binary.deliver F mode e).flags) = (out, fl) :=
  packed_opSpec_iff F (deliverQ_spec F.fmt .afterRounding mode e) ins out fl

theorem sqrtTo_opSpec_iff {G : Interchange} (mode : RoundingMode) (x : Binary G) (out : Fields) (fl : Flags) :
    OpSpec F.encoding (NaNSpec.ofFun (fun _ => F.encoding.defaultNaN false))
      .afterRounding mode [x.fields] (exactSqrt x.datum) out fl ↔
      ((Binary.sqrtTo F x mode).value.fields, (Binary.sqrtTo F x mode).flags) = (out, fl) :=
  packed_opSpec_iff F (sqrt_delivered F mode x) [x.fields] out fl

theorem in_range {neg : Bool} {q : ℚ} {mode : RoundingMode} {res : Datum} {fl : Flags}
    (hq : q ≤ F.fmt.maxFinite)
    (h : RoundSpec F.fmt .afterRounding mode neg q res fl) :
    ∃ r, F.fmt.grid.RoundMag mode neg q r ∧ res = .fin neg r := by
  obtain ⟨r, _, hr, _, hres, _⟩ := h
  simp only [Rat.cast_id] at hr
  have hmax : r ≤ F.fmt.maxFinite := by
    obtain ⟨d, u, hd, hu, h | h⟩ := hr.bounds
    · exact h ▸ hd.2.1.trans hq
    · rw [h]; exact hu.2.2 _ F.fmt.rep_maxFinite hq
  exact ⟨r, hr, by simpa only [ite_eq_right (not_lt.mpr hmax)] using hres⟩

theorem signed_bounds {neg : Bool} {q : ℚ} {lo hi : Datum} {fl fu : Flags}
    (hq : q ≤ F.fmt.maxFinite)
    (hl : RoundSpec F.fmt .afterRounding .towardNegative neg q lo fl)
    (hu : RoundSpec F.fmt .afterRounding .towardPositive neg q hi fu) :
    ∃ l u : ℚ, lo = .fin neg l ∧ hi = .fin neg u ∧
      Std.signed neg l ≤ Std.signed neg q ∧ Std.signed neg q ≤ Std.signed neg u := by
  obtain ⟨l, ⟨d₁, u₁, hd₁, hu₁, hl⟩, elo⟩ := in_range F hq hl
  obtain ⟨u, ⟨d₂, u₂, hd₂, hu₂, hu⟩, ehi⟩ := in_range F hq hu
  refine ⟨l, u, elo, ehi, ?_⟩
  rw [hl, hu]
  cases neg
  · exact ⟨hd₁.2.1, hu₂.2.1⟩
  · exact ⟨neg_le_neg hu₁.2.1, neg_le_neg hd₂.2.1⟩

theorem directed_bounds {q : ℚ} {lo hi : Datum} {fl fu : Flags}
    (hq : |q| ≤ F.fmt.maxFinite)
    (hl : RoundSpec F.fmt .afterRounding .towardNegative (decide (q < 0)) |q| lo fl)
    (hu : RoundSpec F.fmt .afterRounding .towardPositive (decide (q < 0)) |q| hi fu) :
    ∃ l u : ℚ, lo = .fin (decide (q < 0)) l ∧ hi = .fin (decide (q < 0)) u ∧
      Std.signed (decide (q < 0)) l ≤ q ∧ q ≤ Std.signed (decide (q < 0)) u := by
  have h : Std.signed (decide (q < 0)) |q| = q := by
    by_cases hn : q < 0
    · simp [Std.signed, hn, abs_of_neg hn]
    · simp [Std.signed, hn, abs_of_nonneg (le_of_not_gt hn)]
  simpa only [h] using signed_bounds F hq hl hu

theorem logBInt_valid (policy : IntOverflowPolicy) (t : IntFormat) (x : Binary F) :
    (Binary.logBInt policy t x).flags.invalidOperation = false ↔
      ∃ s m, x.datum = .fin s m ∧ 0 < m ∧ t.lo ≤ Int.log 2 m ∧ Int.log 2 m ≤ t.hi := by
  cases hd : x.datum with
  | nan _ | inf _ => simp [Binary.logBInt, hd]
  | fin s m =>
    have hm := F.encoding.decode_nonneg _ _ _ hd
    rcases hm.eq_or_lt with rfl | hp
    · simp [Binary.logBInt, hd]
    · simp only [Binary.logBInt, hd, ite_eq_right hp.ne', Grid.floorLog2_eq hp]
      split_ifs <;> simp_all [Result.pure, Flags.empty]

end Silmaril.Proofs.Numeric.Ieee754.Binary
