module

public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Basic
public import Silmaril.Wasm.Wat.Print.Common
public import Silmaril.Wasm.Text.MagBits.Thms

@[expose] public section

/-! # Exact canonical spelling of float constants

`Wat.Print.floatBits` writes every IEEE bit pattern as a hexadecimal float, `inf` or
`nan:0x…`. For every `t : FloatType` and every `bits : BitVec t.width`, the text satisfies the
float literal grammar `FN t` with exactly `bits` (`floatBits_FN`): signed zeros, both infinities,
NaNs of either sign with every payload, subnormals and normals. The proof reads the text back
through `FMag` and evaluates `magBits` with the Lean core IEEE model
(`Float.Model.UnpackedFloat.round` and `pack`) on an exactly representable value, through the
renderer-agnostic `Text.magBits_hex_normal`/`_subnormal` (`Wasm.Text.MagBits`). Every character is an identifier character other than `$` and `@`
(`floatBits_safe`).
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Float

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text Silmaril.Wasm.Text.ValuesExamples
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Wasm.Wat.Print (hexDigit digitsAux hexFixed dropTrailingZeros floatBits expSuffix
  digits hex nat)
open Float.Model Float.Model.UnpackedFloat

/-- The value of a digit string. -/
def dval (rad : Nat) (val : Char → Nat) (cs : List Char) : Nat :=
  cs.foldl (fun a c => rad * a + val c) 0

theorem dval_snoc (rad : Nat) (val : Char → Nat) (cs : List Char) (c : Char) :
    dval rad val (cs ++ [c]) = rad * dval rad val cs + val c := by
  simp [dval, List.foldl_append]

theorem digits_dval {rad : Nat} {isD : Char → Bool} {val : Char → Nat} :
    ∀ {cs : List Char}, (∀ c ∈ cs, isD c = true) → cs ≠ [] → Digits rad isD val cs (dval rad val cs) := by
  intro cs
  induction cs using List.reverseRecOn with
  | nil => intro _ h; exact absurd rfl h
  | append_singleton cs c ih =>
    intro hd _
    by_cases hcs : cs = []
    · subst hcs
      simpa [dval] using Digits.one (rad := rad) (val := val) (hd c (by simp))
    · rw [dval_snoc]
      exact Digits.snoc (ih (fun x hx => hd x (by simp [hx])) hcs) (hd c (by simp))

theorem hexDigit_mod (n : Nat) : hexDigit n = hexDigit (n % 16) := by
  unfold hexDigit; rw [Nat.mod_mod]

theorem hexDigit_hex : ∀ r : Fin 16, isHex (hexDigit r) = true ∧ hexVal (hexDigit r) = r := by
  decide

theorem hexDigit_dec : ∀ r : Fin 10, isDec (hexDigit r) = true ∧ decVal (hexDigit r) = r := by
  decide

theorem hexDigit_hex' (n : Nat) : isHex (hexDigit n) = true ∧ hexVal (hexDigit n) = n % 16 := by
  rw [hexDigit_mod]; exact hexDigit_hex ⟨n % 16, Nat.mod_lt _ (by decide)⟩

theorem digitsAux_spec (base : Nat) (hb : 2 ≤ base) (isD : Char → Bool) (val : Char → Nat)
    (hv : ∀ r < base, isD (hexDigit r) = true ∧ val (hexDigit r) = r) :
    ∀ fuel n acc, n < fuel → ∃ ds, digitsAux base fuel n acc = ds ++ acc ∧ ds ≠ [] ∧
      (∀ c ∈ ds, isD c = true) ∧ dval base val ds = n := by
  intro fuel
  induction fuel with
  | zero => intro n acc h; omega
  | succ fuel ih =>
    intro n acc hn
    have hr : n % base < base := Nat.mod_lt _ (by omega)
    obtain ⟨hd1, hd2⟩ := hv _ hr
    unfold digitsAux
    by_cases hlt : n < base
    · simp only [hlt, ↓reduceIte]
      refine ⟨[hexDigit (n % base)], rfl, by simp, by simpa using hd1, ?_⟩
      simpa [dval, Nat.mod_eq_of_lt hlt] using hd2
    · simp only [hlt, ↓reduceIte]
      have hlt' : n / base < fuel := by
        have : n / base < n := Nat.div_lt_self (by omega) (by omega)
        omega
      obtain ⟨ds, he, hne, hall, hval⟩ := ih (n / base) (hexDigit (n % base) :: acc) hlt'
      refine ⟨ds ++ [hexDigit (n % base)], by simp [he], by simp, ?_, ?_⟩
      · intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact hall c hc
        · simp at hc; subst hc; exact hd1
      · rw [dval_snoc, hval, hd2]; exact Nat.div_add_mod n base

theorem hexFixed_spec : ∀ w n acc, ∃ ds, hexFixed w n acc = ds ++ acc ∧ ds.length = w ∧
    (∀ c ∈ ds, isHex c = true) ∧ dval 16 hexVal ds = n % 16 ^ w := by
  intro w
  induction w with
  | zero => intro n acc; exact ⟨[], rfl, rfl, by simp, by simp [dval, Nat.mod_one]⟩
  | succ w ih =>
    intro n acc
    obtain ⟨ds, he, hl, hall, hval⟩ := ih (n / 16) (hexDigit n :: acc)
    refine ⟨ds ++ [hexDigit n], by simp [hexFixed, he], by simp [hl], ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hall c hc
      · simp at hc; subst hc; exact (hexDigit_hex' n).1
    · rw [dval_snoc, hval, (hexDigit_hex' n).2, Nat.pow_succ, Nat.mul_comm (16 ^ w) 16, Nat.mod_mul]
      omega

theorem mem_takeWhile {α : Type} {p : α → Bool} : ∀ {l : List α} {c : α},
    c ∈ l.takeWhile p → p c = true
  | [], _, h => by simp at h
  | x :: xs, c, h => by
    simp only [List.takeWhile_cons] at h
    split at h
    · rename_i hx
      rcases List.mem_cons.mp h with rfl | h
      · exact hx
      · exact mem_takeWhile h
    · simp at h

theorem dropTrailingZeros_spec (cs : List Char) :
    ∃ tz, cs = dropTrailingZeros cs ++ List.replicate tz '0' := by
  unfold dropTrailingZeros
  have h := (List.takeWhile_append_dropWhile (p := (· == '0')) (l := cs.reverse))
  have hz : ∀ c ∈ cs.reverse.takeWhile (· == '0'), c = '0' := by
    intro c hc
    have := mem_takeWhile hc
    simpa using this
  refine ⟨(cs.reverse.takeWhile (· == '0')).length, ?_⟩
  have hrep : cs.reverse.takeWhile (· == '0') =
      List.replicate (cs.reverse.takeWhile (· == '0')).length '0' :=
    List.eq_replicate_iff.mpr ⟨rfl, hz⟩
  conv_lhs => rw [← List.reverse_reverse cs, ← h]
  rw [List.reverse_append, ← hrep]
  congr 1
  conv_lhs => rw [hrep]
  rw [List.reverse_replicate, ← hrep]

theorem dval_replicate (cs : List Char) (tz : Nat) :
    dval 16 hexVal (cs ++ List.replicate tz '0') = dval 16 hexVal cs * 16 ^ tz := by
  induction tz with
  | zero => simp
  | succ tz ih =>
    rw [List.replicate_succ', ← List.append_assoc, dval_snoc, ih, Nat.pow_succ]
    simp [hexVal]
    rw [Nat.mul_comm 16, Nat.mul_assoc]



theorem digits_spec (base : Nat) (hb : 2 ≤ base) (isD : Char → Bool) (val : Char → Nat)
    (hv : ∀ r < base, isD (hexDigit r) = true ∧ val (hexDigit r) = r) (n : Nat) :
    Digits base isD val (digits base n) n ∧ ∀ c ∈ digits base n, isD c = true := by
  obtain ⟨ds, he, hne, hall, hval⟩ := digitsAux_spec base hb isD val hv (n + 1) n [] (by omega)
  have : digits base n = ds := by simpa [digits] using he
  rw [this]
  refine ⟨?_, hall⟩
  have := digits_dval (rad := base) (val := val) hall hne
  rwa [hval] at this

theorem num_nat (n : Nat) : Num (nat n).toList n ∧ ∀ c ∈ (nat n).toList, isDec c = true := by
  have := digits_spec 10 (by decide) isDec decVal
    (fun r hr => hexDigit_dec ⟨r, hr⟩) n
  simp only [nat, String.toList_ofList]
  exact ⟨num_digits.mpr this.1, this.2⟩

theorem hexNum_digits16 (n : Nat) : HexNum (digits 16 n) n ∧ ∀ c ∈ digits 16 n, isHex c = true := by
  have := digits_spec 16 (by decide) isHex hexVal
    (fun r hr => hexDigit_hex ⟨r, hr⟩) n
  exact ⟨hexNum_digits.mpr this.1, this.2⟩

theorem expPart_suffix (e : Int) : ExpPart true (expSuffix e).toList e := by
  right
  cases e with
  | ofNat n =>
    refine ⟨'p', ['+'], (nat n).toList, 1, n, ?_, Or.inl rfl, Or.inr (Or.inl ⟨rfl, rfl⟩),
      (num_nat n).1, by simp⟩
    simp [expSuffix]
  | negSucc n =>
    refine ⟨'p', ['-'], (nat (n + 1)).toList, -1, n + 1, ?_, Or.inl rfl,
      Or.inr (Or.inr ⟨rfl, rfl⟩), (num_nat (n + 1)).1, by simp; omega⟩
    simp [expSuffix]

theorem fn_of_body (t : FloatType) (bits : BitVec t.width) (neg : Prop) [Decidable neg] {bc : Chars}
    {v : FloatMag} {n : Nat} (hmag : FMag bc v) (hb : magBits t v = some n)
    (hN : bits.toNat = (if neg then 2 ^ (t.width - 1) else 0) + n) :
    FN t ((if neg then "-" else "").toList ++ bc) bits := by
  by_cases hneg : neg
  · simp only [hneg, ↓reduceIte] at hN ⊢
    refine ⟨['-'], bc, -1, v, n, rfl, Or.inr (Or.inr ⟨rfl, rfl⟩), hmag, hb, ?_⟩
    apply BitVec.eq_of_toNat_eq
    simp only [↓reduceIte, BitVec.toNat_ofNat]
    rw [Nat.add_comm n, ← hN, Nat.mod_eq_of_lt bits.isLt]
  · simp only [hneg, ↓reduceIte, Nat.zero_add] at hN ⊢
    refine ⟨[], bc, 1, v, n, rfl, Or.inl ⟨rfl, rfl⟩, hmag, hb, ?_⟩
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    have h1 : ¬ ((1 : Int) = -1) := by decide
    simp only [h1, ↓reduceIte]
    rw [← hN, Nat.mod_eq_of_lt bits.isLt]

/-- The fraction digits of the printer, as a hexadecimal numeral `v` of `k` digits with
`aligned = v * 16 ^ (w - k)`. -/
theorem fracHex_spec (w aligned : Nat) (hal : aligned < 16 ^ w) (h0 : aligned ≠ 0) :
    ∃ v k, HexNum (dropTrailingZeros (hexFixed w aligned [])) v ∧
      digitCount (dropTrailingZeros (hexFixed w aligned [])) = k ∧ k ≤ w ∧
      aligned = v * 16 ^ (w - k) ∧
      ∀ c ∈ dropTrailingZeros (hexFixed w aligned []), isHex c = true := by
  obtain ⟨ds, he, hl, hall, hval⟩ := hexFixed_spec w aligned []
  rw [List.append_nil] at he
  rw [he]
  obtain ⟨tz, htz⟩ := dropTrailingZeros_spec ds
  generalize hp : dropTrailingZeros ds = p at htz
  have hpall : ∀ c ∈ p, isHex c = true := fun c hc => hall c (by rw [htz]; simp [hc])
  have hlen : p.length + tz = w := by rw [← hl, htz]; simp
  have hv : aligned = dval 16 hexVal p * 16 ^ tz := by
    rw [← dval_replicate, ← htz, hval, Nat.mod_eq_of_lt hal]
  have hpne : p ≠ [] := by
    rintro rfl
    simp [dval] at hv
    exact h0 hv
  have hdc : digitCount p = p.length := by
    unfold digitCount
    rw [List.filter_eq_self.mpr]
    intro c hc
    have := hpall c hc
    simp only [isHex, decide_eq_true_eq] at this
    simp only [ne_eq, decide_eq_true_eq]
    rintro rfl
    simp [IsHexDigit] at this
  refine ⟨dval 16 hexVal p, p.length, hexNum_digits.mpr (digits_dval hpall hpne), hdc, by omega,
    ?_, hpall⟩
  rw [hv, show w - p.length = tz by omega]

theorem bits_split (N eb fb : Nat) (h : N < 2 * 2 ^ (eb + fb)) :
    N = (if N / 2 ^ (fb + eb) % 2 = 1 then 2 ^ (eb + fb) else 0) +
      ((N / 2 ^ fb % 2 ^ eb) * 2 ^ fb + N % 2 ^ fb) ∧
    (N / 2 ^ fb % 2 ^ eb) * 2 ^ fb + N % 2 ^ fb < 2 ^ (eb + fb) := by
  have hmod : N % 2 ^ (fb + eb) = N % 2 ^ fb + 2 ^ fb * (N / 2 ^ fb % 2 ^ eb) := by
    rw [Nat.pow_add, Nat.mod_mul]
  have hdiv := Nat.div_add_mod N (2 ^ (fb + eb))
  have hq : N / 2 ^ (fb + eb) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.add_comm fb]; omega
  have hlt := Nat.mod_lt N (Nat.two_pow_pos (fb + eb))
  rw [Nat.mul_comm (2 ^ fb)] at hmod
  rw [Nat.add_comm fb eb] at hmod hdiv hq hlt ⊢
  generalize N / 2 ^ fb % 2 ^ eb * 2 ^ fb = A at hmod ⊢
  generalize N % 2 ^ fb = B at hmod ⊢
  generalize hP : 2 ^ (eb + fb) = P at hmod hdiv hq hlt ⊢
  generalize hQ : N / P = Q at hdiv hq ⊢
  rw [Nat.mod_eq_of_lt hq]
  constructor
  · split <;> rename_i hs
    · subst hs; omega
    · have : Q = 0 := by omega
      subst this; omega
  · omega

theorem aligned_lt {fb f : Nat} (hf : f < 2 ^ fb) :
    f * 2 ^ (4 * ((fb + 3) / 4) - fb) < 16 ^ ((fb + 3) / 4) := by
  have e : (16 : Nat) ^ ((fb + 3) / 4) = 2 ^ fb * 2 ^ (4 * ((fb + 3) / 4) - fb) := by
    rw [← Nat.pow_add, show fb + (4 * ((fb + 3) / 4) - fb) = 4 * ((fb + 3) / 4) by omega,
      Nat.pow_mul]
  rw [e]
  exact Nat.mul_lt_mul_of_pos_right hf (Nat.two_pow_pos _)

theorem pow16 (j : Nat) : (16 : Nat) ^ j = 2 ^ (4 * j) := by rw [Nat.pow_mul]

/-- The printed fraction digits, as the mantissa and exponent the grammar reads. -/
theorem frac_rel {fb f : Nat} (hf : f < 2 ^ fb) (hf0 : f ≠ 0) :
    ∃ v k, HexNum (dropTrailingZeros (hexFixed ((fb + 3) / 4) (f * 2 ^ (4 * ((fb + 3) / 4) - fb)) [])) v ∧
      digitCount (dropTrailingZeros (hexFixed ((fb + 3) / 4) (f * 2 ^ (4 * ((fb + 3) / 4) - fb)) [])) = k ∧
      k ≤ (fb + 3) / 4 ∧
      v * 2 ^ (4 * ((fb + 3) / 4 - k)) = f * 2 ^ (4 * ((fb + 3) / 4) - fb) ∧
      ∀ c ∈ dropTrailingZeros (hexFixed ((fb + 3) / 4) (f * 2 ^ (4 * ((fb + 3) / 4) - fb)) []),
        isHex c = true := by
  obtain ⟨v, k, h1, h2, h3, h4, h5⟩ := fracHex_spec ((fb + 3) / 4) _ (aligned_lt hf)
    (Nat.mul_ne_zero hf0 (Nat.two_pow_pos _).ne')
  exact ⟨v, k, h1, h2, h3, by rw [h4, pow16], h5⟩

theorem floatBits_FN (t : FloatType) (bits : BitVec t.width) :
    FN t (floatBits (exponBits t) (signifBits t) bits.toNat).toList bits := by
  obtain ⟨-, -, hw⟩ := floatFormat_facts t
  have hNlt : bits.toNat < 2 * 2 ^ (exponBits t + signifBits t) := by
    have h := bits.isLt
    have e : 2 ^ t.width = 2 * 2 ^ (exponBits t + signifBits t) := by
      rw [hw, ← Nat.pow_succ', show 1 + exponBits t + signifBits t =
        (exponBits t + signifBits t) + 1 by omega]
    omega
  obtain ⟨hsplit, hmag⟩ := bits_split _ _ _ hNlt
  have hw1 : t.width - 1 = exponBits t + signifBits t := by omega
  rw [← hw1] at hsplit hmag
  simp only [floatBits]
  have hfb := Nat.mod_lt bits.toNat (Nat.two_pow_pos (signifBits t))
  have hxb := Nat.mod_lt (bits.toNat / 2 ^ signifBits t) (Nat.two_pow_pos (exponBits t))
  generalize hf : bits.toNat % 2 ^ signifBits t = f at hsplit hmag hfb ⊢
  generalize hx : bits.toNat / 2 ^ signifBits t % 2 ^ exponBits t = x at hsplit hmag hxb ⊢
  split <;> rename_i hxm
  · split <;> rename_i hf0
    · -- infinity
      simp only [String.toList_append]
      refine fn_of_body t bits _ (v := .inf) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) ?_ hsplit
      simp [magBits, infBits, hxm, hf0]
    · -- NaN with payload
      simp only [String.toList_append, hex, String.toList_ofList, List.append_assoc]
      have hfm : FMag ("nan:".toList ++ ("0x".toList ++ digits 16 f)) (.nanPayload f) :=
        Or.inr (Or.inr (Or.inr (Or.inr ⟨digits 16 f, f, by simp, (hexNum_digits16 f).1, rfl⟩)))
      refine fn_of_body t bits _ hfm ?_ hsplit
      have h1 : 1 ≤ f ∧ f < 2 ^ signifBits t := ⟨by omega, hfb⟩
      simp only [magBits, h1, and_self, ↓reduceIte, infBits, hxm]
  · split <;> rename_i hx0
    · split <;> rename_i hf0
      · -- signed zero
        simp only [String.toList_append]
        have hfm : FMag "0x0p+0".toList (.hex 0 0) := fmag_iff.mpr (by decide)
        refine fn_of_body t bits _ hfm ?_ hsplit
        rw [hx0, hf0]
        have : infBits t ≠ 0 := by
          unfold infBits
          have := Nat.one_lt_two_pow_iff.mpr (show exponBits t ≠ 0 by cases t <;> decide)
          exact Nat.mul_ne_zero (by omega) (Nat.two_pow_pos _).ne'
        simp [magBits, Ne.symm this]
      · -- subnormal
        simp only [String.toList_append, String.toList_ofList, List.append_assoc]
        obtain ⟨v, k, hv, hk, hkw, hrel, -⟩ := frac_rel hfb hf0
        generalize dropTrailingZeros _ = fr at hv hk
        have hfm : FMag ("0x0.".toList ++
            (fr ++ (expSuffix (1 - ((2 ^ (exponBits t - 1) - 1 : Nat) : Int))).toList))
            (.hex (0 * 16 ^ k + v) ((1 - ((2 ^ (exponBits t - 1) - 1 : Nat) : Int)) - 4 * k)) := by
          refine Or.inr (Or.inl ⟨'0' :: '.' :: fr, _, _, k, _, by simp, ?_, expPart_suffix _, rfl⟩)
          exact Or.inr (Or.inr ⟨['0'], fr, 0, v, rfl, HexNum.one (by decide), hv, hk.symm, rfl⟩)
        refine fn_of_body t bits _ hfm ?_ hsplit
        rw [hx0, Nat.zero_mul, Nat.zero_add, Nat.zero_mul, Nat.zero_add]
        refine magBits_hex_subnormal t hf0 hfb hrel ?_
        obtain ⟨h1, h2, -⟩ := floatFormat_facts t
        unfold Format.minExponent Format.mantissaBits
        rw [h1, h2]
        have : 1 ≤ 2 ^ (exponBits t - 1) := Nat.one_le_two_pow
        push_cast [Int.ofNat_sub this]
        omega
    · -- normal
      have hx1 : 1 ≤ x := by omega
      have hx2 : x + 1 < 2 ^ exponBits t := by omega
      have hhex1 : HexNum ['1'] 1 := by
        have h : hexVal '1' = 1 := by decide
        exact h ▸ HexNum.one (by decide)
      have hb : ((2 ^ (exponBits t - 1) - 1 : Nat) : Int) = 2 ^ (exponBits t - 1) - 1 := by
        have : 1 ≤ 2 ^ (exponBits t - 1) := Nat.one_le_two_pow
        push_cast [Int.ofNat_sub this]; rfl
      by_cases hf0 : f = 0
      · simp only [hf0, ↓reduceIte, String.toList_append, List.append_assoc]
        have hfm : FMag ("0x1".toList ++
            (expSuffix ((x : Int) - ((2 ^ (exponBits t - 1) - 1 : Nat) : Int))).toList)
            (.hex 1 (((x : Int) - ((2 ^ (exponBits t - 1) - 1 : Nat) : Int)) - 4 * 0)) :=
          Or.inr (Or.inl ⟨['1'], _, 1, 0, _, by simp, Or.inl ⟨hhex1, rfl⟩, expPart_suffix _, rfl⟩)
        rw [hf0] at hsplit
        refine fn_of_body t bits _ hfm ?_ hsplit
        refine magBits_hex_normal t (a := signifBits t) (b := 0) hx1 hx2 (Nat.two_pow_pos _)
          (by simp) ?_
        omega
      · simp only [hf0, ↓reduceIte, String.toList_append, String.toList_ofList, List.append_assoc]
        obtain ⟨v, k, hv, hk, hkw, hrel, -⟩ := frac_rel hfb hf0
        generalize dropTrailingZeros _ = fr at hv hk
        have hfm : FMag ("0x1.".toList ++
            (fr ++ (expSuffix ((x : Int) - ((2 ^ (exponBits t - 1) - 1 : Nat) : Int))).toList))
            (.hex (1 * 16 ^ k + v)
              (((x : Int) - ((2 ^ (exponBits t - 1) - 1 : Nat) : Int)) - 4 * k)) := by
          refine Or.inr (Or.inl ⟨'1' :: '.' :: fr, _, _, k, _, by simp, ?_, expPart_suffix _, rfl⟩)
          exact Or.inr (Or.inr ⟨['1'], fr, 1, v, rfl, hhex1, hv, hk.symm, rfl⟩)
        refine fn_of_body t bits _ hfm ?_ hsplit
        have hw4 : signifBits t ≤ 4 * ((signifBits t + 3) / 4) := by omega
        refine magBits_hex_normal t (a := 4 * ((signifBits t + 3) / 4 - k))
          (b := 4 * ((signifBits t + 3) / 4) - signifBits t) hx1 hx2 hfb ?_ ?_
        · rw [Nat.add_mul, hrel, Nat.add_mul, Nat.one_mul, pow16, ← Nat.pow_add, ← Nat.pow_add]
          congr 2
          omega
        · omega

/-- Characters of float literals: identifier characters other than `$` and `@`. -/
def Safe (c : Char) : Prop := IsIdChar c ∧ c ≠ '$' ∧ c ≠ '@'

instance (c : Char) : Decidable (Safe c) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem safe_of_hex {c : Char} (h : isHex c = true) : Safe c := by
  simp only [isHex, decide_eq_true_eq, IsHexDigit] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨Or.inl ⟨h1, h2⟩, ?_, ?_⟩ <;> rintro rfl <;>
      first | exact absurd h1 (by decide) | exact absurd h2 (by decide)
  · refine ⟨Or.inr (Or.inr (Or.inl ⟨h1, Char.le_trans h2 (by decide)⟩)), ?_, ?_⟩ <;>
      rintro rfl <;> exact absurd h1 (by decide)
  · refine ⟨Or.inr (Or.inl ⟨h1, Char.le_trans h2 (by decide)⟩), ?_, ?_⟩ <;>
      rintro rfl <;> exact absurd h1 (by decide)

theorem safe_of_dec {c : Char} (h : isDec c = true) : Safe c := by
  simp only [isDec, decide_eq_true_eq] at h
  refine ⟨Or.inl h, ?_, ?_⟩ <;> rintro rfl <;>
    first | exact absurd h.1 (by decide) | exact absurd h.2 (by decide)

def SafeStr (cs : List Char) : Prop := ∀ c ∈ cs, Safe c

theorem safeStr_append {a b : List Char} (ha : SafeStr a) (hb : SafeStr b) : SafeStr (a ++ b) := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact ha c h
  · exact hb c h

theorem safeStr_lit (s : String) (h : ∀ c ∈ s.toList, Safe c := by decide) : SafeStr s.toList := h

theorem safeStr_suffix (e : Int) : SafeStr (expSuffix e).toList := by
  cases e with
  | ofNat n =>
    simp only [expSuffix, String.toList_append]
    exact safeStr_append (safeStr_lit "p+") fun c hc => safe_of_dec ((num_nat n).2 c hc)
  | negSucc n =>
    simp only [expSuffix, String.toList_append]
    exact safeStr_append (safeStr_lit "p-") fun c hc => safe_of_dec ((num_nat (n + 1)).2 c hc)

theorem safeStr_sign (p : Prop) [Decidable p] : SafeStr (if p then "-" else "").toList := by
  split
  · exact safeStr_lit "-"
  · exact safeStr_lit ""

theorem floatBits_safe (eb fb N : Nat) :
    SafeStr (floatBits eb fb N).toList ∧ (floatBits eb fb N).toList ≠ [] := by
  have hfr : SafeStr (dropTrailingZeros (hexFixed ((fb + 3) / 4) (N % 2 ^ fb * 2 ^ (4 * ((fb + 3) / 4) - fb)) [])) := by
    obtain ⟨ds, he, -, hall, -⟩ := hexFixed_spec ((fb + 3) / 4) (N % 2 ^ fb * 2 ^ (4 * ((fb + 3) / 4) - fb)) []
    rw [List.append_nil] at he
    rw [he]
    obtain ⟨tz, htz⟩ := dropTrailingZeros_spec ds
    intro c hc
    exact safe_of_hex (hall c (by rw [htz]; exact List.mem_append_left _ hc))
  simp only [floatBits]
  split
  · split
    · simp only [String.toList_append]
      exact ⟨safeStr_append (safeStr_sign _) (safeStr_lit "inf"), by simp⟩
    · simp only [String.toList_append, hex, String.toList_ofList]
      refine ⟨safeStr_append (safeStr_append (safeStr_sign _) (safeStr_lit "nan:"))
        (safeStr_append (safeStr_lit "0x") fun c hc => safe_of_hex ((hexNum_digits16 _).2 c hc)),
        by simp⟩
  · split
    · split
      · simp only [String.toList_append]
        exact ⟨safeStr_append (safeStr_sign _) (safeStr_lit "0x0p+0"), by simp⟩
      · simp only [String.toList_append, String.toList_ofList]
        exact ⟨safeStr_append (safeStr_append (safeStr_append (safeStr_sign _)
          (safeStr_lit "0x0.")) hfr) (safeStr_suffix _), by simp⟩
    · by_cases hf0 : N % 2 ^ fb = 0
      · simp only [hf0, ↓reduceIte, String.toList_append]
        exact ⟨safeStr_append (safeStr_append (safeStr_sign _) (safeStr_lit "0x1"))
          (safeStr_suffix _), by simp⟩
      · simp only [hf0, ↓reduceIte, String.toList_append, String.toList_ofList]
        exact ⟨safeStr_append (safeStr_append (safeStr_sign _)
          (safeStr_append (safeStr_lit "0x1.") hfr)) (safeStr_suffix _), by simp⟩

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Float

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text Silmaril.Wasm.Text.ValuesExamples
open Silmaril.Wasm.Binaryen.Toolkit Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat

/-- The canonical spelling of a float constant (`floatBitsSyntax?`'s text). -/
def floatText : (t : FloatType) → BitVec t.width → String
  | .f32, b => Silmaril.Wasm.Wat.Print.f32Bits b
  | .f64, b => Silmaril.Wasm.Wat.Print.f64Bits b

theorem floatText_FN (t : FloatType) (bits : BitVec t.width) :
    FN t (floatText t bits).toList bits := by
  cases t <;> exact Float.floatBits_FN _ bits

theorem floatText_kwOK (t : FloatType) (bits : BitVec t.width) : KwOK (floatText t bits) := by
  have key : ∀ s : String, (Float.SafeStr s.toList ∧ s.toList ≠ []) → KwOK s := by
    rintro s ⟨hs, hne⟩
    obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil hne
    have h0 := hs c (by rw [hc]; simp)
    refine ⟨hne, fun d hd => (hs d hd).1, ?_, ?_⟩ <;> rw [hc] <;> simp only [List.head?_cons,
      ne_eq, Option.some.injEq]
    · exact h0.2.1
    · exact h0.2.2
  cases t
  · exact key _ (Float.floatBits_safe 8 23 bits.toNat)
  · exact key _ (Float.floatBits_safe 11 52 bits.toNat)

theorem floatBitsSyntax?_eq (t : FloatType) (bits : BitVec t.width) :
    floatBitsSyntax? t bits =
      if bits ∈ fnCands t (floatText t bits).toList then some (K (floatText t bits)) else none := by
  cases t <;> rfl

/-- **Float constants are always spelled, exactly.** -/
theorem floatBitsSyntax?_out (t : FloatType) (bits : BitVec t.width) :
    Out (floatBitsSyntax? t bits) := by
  refine ⟨K (floatText t bits), ?_, kw_printable (floatText_kwOK t bits)⟩
  rw [floatBitsSyntax?_eq, ite_eq_left (fn_iff.mp (floatText_FN t bits))]

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
