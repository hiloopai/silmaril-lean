module

public import Silmaril.Wasm.Text.Values

@[expose] public section

/-! # Proofs: `Text.magBits` of an exactly representable hexadecimal float

These facts are about the WebAssembly text format's float meaning `Text.magBits` and the Lean
core IEEE model (`Float.Model.UnpackedFloat.round` and `pack`). They depend on no printer's
spelling. They were extracted from the Binaryen printer proof (`WatSyntaxTotal.Float`), which
now uses them through the header `Wasm.Text.MagBits.Thms`.

* `round_exact`: rounding a value that is exactly representable, with the format's target
  exponent, returns it unchanged.
* `pack_normal`, `pack_subnormal`: packing a normal or subnormal finite value gives its
  exponent and significand fields.
* `magBits_hex_normal`, `magBits_hex_subnormal`: so `magBits t (.hex m e)` is the bit pattern
  of the normal or subnormal value that `m · 2^e` denotes exactly.
-/

namespace Silmaril.Proofs.Wasm.Text.MagBits

open Silmaril.Wasm Silmaril.Wasm.Text
open Float.Model Float.Model.UnpackedFloat

theorem shift_exact (M : Nat) : ∀ n : Nat,
    (ExtendedMantissa.ofMantissaAndAccuracy (M * 2 ^ n) .exact) >>> n = ⟨M, false, false⟩ := by
  intro n
  induction n generalizing M with
  | zero => simp [ExtendedMantissa.ofMantissaAndAccuracy]; rfl
  | succ n ih =>
    show Nat.repeat ExtendedMantissa.shiftRightOne (n + 1) _ = _
    rw [Nat.repeat]
    have := ih (2 * M)
    rw [show 2 * M * 2 ^ n = M * 2 ^ (n + 1) by rw [Nat.pow_succ, Nat.mul_comm 2 M, Nat.mul_assoc, Nat.mul_comm 2]] at this
    change Nat.repeat ExtendedMantissa.shiftRightOne n _ = _ at this
    rw [this]
    simp [ExtendedMantissa.shiftRightOne]

theorem log2_mul_pow {M : Nat} (hM : M ≠ 0) (k : Nat) : (M * 2 ^ k).log2 = M.log2 + k := by
  rw [Nat.log2_eq_iff (Nat.mul_ne_zero hM (Nat.two_pow_pos k).ne')]
  have h1 := (Nat.log2_eq_iff hM).mp rfl
  constructor
  · rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ h1.1
  · rw [show M.log2 + k + 1 = (M.log2 + 1) + k by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right h1.2 (Nat.two_pow_pos k)

theorem total_mul_pow {M : Nat} (hM : M ≠ 0) (E : Int) (i : Nat) :
    totalExponent (M * 2 ^ i) (E - i) = totalExponent M E := by
  unfold totalExponent; rw [log2_mul_pow hM]; push_cast; omega

theorem roundWithAccuracy_exact (spec : Format) (s : Sign) {M : Nat} {E : Int} (hM : M ≠ 0)
    (htarget : spec.targetExponent (totalExponent M E) = E) (i : Nat) :
    roundWithAccuracy spec s (M * 2 ^ i) (E - i) .exact = .finite s M E (Nat.pos_of_ne_zero hM) := by
  unfold roundWithAccuracy shiftToTargetExponent shiftToExponent
  simp only [total_mul_pow hM, htarget]
  have h1 : (E - (E - (i : Int))).toNat = i := by omega
  simp only [h1, shift_exact]
  have h2 : E - (i : Int) + (i : Int) = E := by omega
  simp only [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
    Accuracy.roundToNearestEven, h2, htarget]
  have h3 : (E - E).toNat = 0 := by omega
  simp only [h3]
  show (if h : (ExtendedMantissa.ofMantissaAndAccuracy M .exact >>> 0).mantissa = 0 then _ else _) = _
  simp only [ExtendedMantissa.ofMantissaAndAccuracy]
  have e0 : (⟨M, false, false⟩ : ExtendedMantissa) >>> 0 = ⟨M, false, false⟩ := rfl
  simp only [e0]
  simp only [hM, ↓reduceDIte, Int.cast_ofNat_Int, Int.add_zero]

theorem round_exact (spec : Format) (s : Sign) {m M : Nat} {e E : Int} {a b : Nat}
    (hM : M ≠ 0) (hrel : m * 2 ^ a = M * 2 ^ b) (hexp : e + b = E + a)
    (htarget : spec.targetExponent (totalExponent M E) = E) :
    round spec s m e = .finite s M E (Nat.pos_of_ne_zero hM) := by
  by_cases hle : E ≤ e
  · obtain ⟨j, hj⟩ : ∃ j : Nat, e = E + j := ⟨(e - E).toNat, by omega⟩
    have hab : a = b + j := by omega
    subst hab
    have hm : m * 2 ^ j = M := by
      have h' : m * 2 ^ j * 2 ^ b = M * 2 ^ b := by
        rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm]; exact hrel
      exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos b) h'
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact hM hm.symm
    have ht : totalExponent m e = totalExponent M E := by
      rw [← hm, show E = e - j by omega, total_mul_pow hm0]
    unfold round decreaseExponent
    simp only [ht, htarget]
    have h1 : (e - E).toNat = j := by omega
    simp only [h1, Nat.shiftLeft_eq, hm, show e - (j : Int) = E by omega]
    have := roundWithAccuracy_exact spec s hM htarget 0
    simpa using this
  · obtain ⟨i, hi⟩ : ∃ i : Nat, E = e + i := ⟨(E - e).toNat, by omega⟩
    have hab : b = a + i := by omega
    subst hab
    have hm : m = M * 2 ^ i := by
      have h' : m * 2 ^ a = M * 2 ^ i * 2 ^ a := by
        rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm]; exact hrel
      exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos a) h'
    subst hm
    have he : e = E - i := by omega
    subst he
    unfold round decreaseExponent
    simp only [total_mul_pow hM, htarget]
    have h1 : (E - (i : Int) - E).toNat = 0 := by omega
    simp only [h1, Nat.shiftLeft_zero, Int.cast_ofNat_Int, Int.sub_zero]
    exact roundWithAccuracy_exact spec s hM htarget i
theorem pack_comp_toNat (spec : Format) (x f : Nat) (hx : x < 2 ^ spec.exponentBits) :
    (packComponents spec .positive (BitVec.ofNat _ x) (BitVec.ofNat _ f)).toNat =
      x * 2 ^ spec.mantissaBitsWithoutImplicit + f % 2 ^ spec.mantissaBitsWithoutImplicit := by
  unfold packComponents
  simp only [BitVec.toNat_append, Sign.toBitVec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)), Nat.shiftLeft_eq]
  simp

theorem log2_normal {fb f : Nat} (hf : f < 2 ^ fb) : (2 ^ fb + f).log2 = fb := by
  rw [Nat.log2_eq_iff (by have := Nat.two_pow_pos fb; omega)]
  constructor <;> [omega; (rw [Nat.pow_succ]; omega)]

theorem pack_normal (spec : Format) {x f : Nat} (hx1 : 1 ≤ x) (hx2 : x + 1 < 2 ^ spec.exponentBits)
    (hf : f < 2 ^ spec.mantissaBitsWithoutImplicit) (h) :
    (UnpackedFloat.pack spec (.finite .positive (2 ^ spec.mantissaBitsWithoutImplicit + f)
      ((x : Int) - spec.exponentBias - spec.mantissaBitsWithoutImplicit) h)).toNat =
      x * 2 ^ spec.mantissaBitsWithoutImplicit + f := by
  unfold UnpackedFloat.pack
  have hb : ((x : Int) - spec.exponentBias - spec.mantissaBitsWithoutImplicit + spec.exponentBias +
      spec.mantissaBitsWithoutImplicit).toNat = x := by omega
  simp only [log2_normal hf, hb, Format.mantissaBits]
  have c1 : ¬ (2 ^ spec.exponentBits ≤ x + 1) := by omega
  have c2 : spec.mantissaBitsWithoutImplicit + 1 = 1 + spec.mantissaBitsWithoutImplicit := by omega
  simp only [c1, c2, ↓reduceIte]
  rw [pack_comp_toNat spec x _ (by omega)]
  congr 1
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt hf]

theorem pack_subnormal (spec : Format) {f : Nat} (hf0 : f ≠ 0)
    (hf : f < 2 ^ spec.mantissaBitsWithoutImplicit) (h) :
    (UnpackedFloat.pack spec (.finite .positive f spec.minExponent h)).toNat = f := by
  unfold UnpackedFloat.pack
  have hlog : f.log2 < spec.mantissaBitsWithoutImplicit := (Nat.log2_lt hf0).mpr hf
  have he := spec.he
  have hb : (spec.minExponent + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat = 1 := by
    unfold Format.minExponent Format.exponentBias Format.mantissaBits
    have : 1 ≤ 2 ^ (spec.exponentBits - 1) := Nat.one_le_two_pow
    rw [Int.ofNat_sub this]
    push_cast
    omega
  have h4 : 4 ≤ 2 ^ spec.exponentBits := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) he
  simp only [hb, Format.mantissaBits]
  have c1 : ¬ (2 ^ spec.exponentBits ≤ 1 + 1) := by omega
  have c2 : ¬ (f.log2 + 1 = 1 + spec.mantissaBitsWithoutImplicit) := by omega
  simp only [c1, c2, ↓reduceIte]
  have := pack_comp_toNat spec 0 f (Nat.two_pow_pos _)
  simp only [Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hf] at this
  exact this

theorem bias_eq (spec : Format) :
    ((spec.exponentBias : Nat) : Int) = 2 ^ (spec.exponentBits - 1) - 1 := by
  unfold Format.exponentBias
  have : 1 ≤ 2 ^ (spec.exponentBits - 1) := Nat.one_le_two_pow
  rw [Int.ofNat_sub this]; push_cast; rfl

theorem round_pack_normal (spec : Format) {m x f : Nat} {e : Int} {a b : Nat}
    (hx1 : 1 ≤ x) (hx2 : x + 1 < 2 ^ spec.exponentBits)
    (hf : f < 2 ^ spec.mantissaBitsWithoutImplicit)
    (hrel : m * 2 ^ a = (2 ^ spec.mantissaBitsWithoutImplicit + f) * 2 ^ b)
    (hexp : e + b = ((x : Int) - spec.exponentBias - spec.mantissaBitsWithoutImplicit) + a) :
    ((round spec .positive m e).pack spec).toNat = x * 2 ^ spec.mantissaBitsWithoutImplicit + f := by
  have hM : 2 ^ spec.mantissaBitsWithoutImplicit + f ≠ 0 := by
    have := Nat.two_pow_pos spec.mantissaBitsWithoutImplicit; omega
  rw [round_exact spec .positive hM hrel hexp ?_]
  · exact pack_normal spec hx1 hx2 hf _
  · unfold Format.targetExponent totalExponent Format.minExponent Format.mantissaBits
    rw [log2_normal hf, bias_eq]
    omega

theorem round_pack_subnormal (spec : Format) {m f : Nat} {e : Int} {a b : Nat} (hf0 : f ≠ 0)
    (hf : f < 2 ^ spec.mantissaBitsWithoutImplicit)
    (hrel : m * 2 ^ a = f * 2 ^ b) (hexp : e + b = spec.minExponent + a) :
    ((round spec .positive m e).pack spec).toNat = f := by
  rw [round_exact spec .positive hf0 hrel hexp ?_]
  · exact pack_subnormal spec hf0 hf _
  · have hlog : f.log2 < spec.mantissaBitsWithoutImplicit := (Nat.log2_lt hf0).mpr hf
    unfold Format.targetExponent totalExponent Format.mantissaBits
    omega


/-- Format facts of a Wasm float type. -/
theorem fmt_facts (t : FloatType) :
    (floatFormat t).exponentBits = exponBits t ∧
      (floatFormat t).mantissaBitsWithoutImplicit = signifBits t ∧
      t.width = 1 + exponBits t + signifBits t := by
  cases t <;> exact ⟨rfl, rfl, rfl⟩

theorem magBits_hex_normal (t : FloatType) {m x f : Nat} {e : Int} {a b : Nat}
    (hx1 : 1 ≤ x) (hx2 : x + 1 < 2 ^ exponBits t) (hf : f < 2 ^ signifBits t)
    (hrel : m * 2 ^ a = (2 ^ signifBits t + f) * 2 ^ b)
    (hexp : e + b = ((x : Int) - (2 ^ (exponBits t - 1) - 1 : Nat) - signifBits t) + a) :
    magBits t (.hex m e) = some (x * 2 ^ signifBits t + f) := by
  obtain ⟨h1, h2, -⟩ := fmt_facts t
  have hm : m ≠ 0 := by
    intro h0
    rw [h0, Nat.zero_mul] at hrel
    have := Nat.two_pow_pos (signifBits t)
    exact Nat.mul_ne_zero (by omega) (Nat.two_pow_pos b).ne' hrel.symm
  have hb : (floatFormat t).exponentBias = 2 ^ (exponBits t - 1) - 1 := by
    unfold Format.exponentBias; rw [h1]
  have hp := round_pack_normal (floatFormat t) (m := m) (x := x) (f := f) (e := e) (a := a) (b := b)
    hx1 (by rw [h1]; exact hx2) (by rw [h2]; exact hf) (by rw [h2]; exact hrel)
    (by rw [hb, h2]; exact hexp)
  rw [h2] at hp
  unfold magBits
  simp only [hm, ↓reduceIte, hp]
  have : x * 2 ^ signifBits t + f ≠ infBits t := by
    unfold infBits
    have : (x + 1) * 2 ^ signifBits t ≤ (2 ^ exponBits t - 1) * 2 ^ signifBits t :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul] at this
    omega
  simp [this]

theorem magBits_hex_subnormal (t : FloatType) {m f : Nat} {e : Int} {a b : Nat}
    (hf0 : f ≠ 0) (hf : f < 2 ^ signifBits t)
    (hrel : m * 2 ^ a = f * 2 ^ b) (hexp : e + b = (floatFormat t).minExponent + a) :
    magBits t (.hex m e) = some f := by
  obtain ⟨h1, h2, -⟩ := fmt_facts t
  have hm : m ≠ 0 := by
    intro h0
    rw [h0, Nat.zero_mul] at hrel
    exact Nat.mul_ne_zero hf0 (Nat.two_pow_pos b).ne' hrel.symm
  have hp := round_pack_subnormal (floatFormat t) hf0 (by rw [h2]; exact hf) hrel hexp
  unfold magBits
  simp only [hm, ↓reduceIte, hp]
  have : f ≠ infBits t := by
    unfold infBits
    have : 1 ≤ 2 ^ exponBits t - 1 := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ exponBits t by cases t <;> decide)
      omega
    have := Nat.mul_le_mul_right (2 ^ signifBits t) this
    omega
  simp [this]


end Silmaril.Proofs.Wasm.Text.MagBits
