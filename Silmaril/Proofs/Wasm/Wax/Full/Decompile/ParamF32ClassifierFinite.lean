module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Literal.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastDispatch.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.F32Classifier.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.F32CastLower.Thms
import Mathlib.Tactic.IntervalCases
import all Init.Data.Repr

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32ClassifierFinite

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The step of `Literal.digits base`. -/
def step (base acc : Nat) (c : Char) : Option Nat :=
  (Literal.digitVal c).bind fun d => if d < base then some (acc * base + d) else none

def DigL (base : Nat) (L : List Char) : Prop := ∀ c ∈ L, ∃ d < base, c = d.digitChar

theorem digitVal_digitChar {d : Nat} (h : d < 16) : Literal.digitVal d.digitChar = some d := by
  interval_cases d <;> rfl

theorem digL_toDigits {b : Nat} (hb : 1 < b) (n : Nat) : DigL b (Nat.toDigits b n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Nat.toDigits_eq_ite hb]
    by_cases h : n < b
    · simp only [h, ↓reduceIte]
      intro c hc; simp at hc; exact ⟨n, h, hc⟩
    · simp only [h, ↓reduceIte]
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact ih (n / b) (Nat.div_lt_self (by omega) hb) c hc
      · simp at hc; exact ⟨n % b, Nat.mod_lt _ (by omega), hc⟩

theorem length_toDigits_le {b : Nat} (hb : 1 < b) (n k : Nat) (hk : 1 ≤ k) (hn : n < b ^ k) :
    (Nat.toDigits b n).length ≤ k := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [Nat.toDigits_eq_ite hb]
    by_cases h : n < b
    · simp [h]
    · simp only [h, ↓reduceIte, List.length_append, List.length_singleton]
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp at hn; omega
        · exact hpos
      have : n / b < b ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [pow_succ] at hn; exact hn
      have := ih (n / b) hk1 this
      omega

theorem foldlM_digL {b : Nat} (hb : b ≤ 16) : ∀ (L : List Char) (a : Nat), DigL b L →
    ∃ v, L.foldlM (step b) a = some (a * b ^ L.length + v) ∧ v < b ^ L.length := by
  intro L
  induction L using List.reverseRecOn with
  | nil => intro a _; exact ⟨0, by simp, by simp⟩
  | append_singleton L c ih =>
    intro a hL
    obtain ⟨v, hv, hvl⟩ := ih a (fun x hx => hL x (by simp [hx]))
    obtain ⟨d, hd, rfl⟩ := hL c (by simp)
    refine ⟨v * b + d, ?_, ?_⟩
    · rw [List.foldlM_append, hv]
      simp [step, digitVal_digitChar (by omega : d < 16), hd, pow_succ]
      ring
    · simp [pow_succ]
      nlinarith

theorem digitChar_props {d : Nat} (h : d < 16) :
    d.digitChar ≠ '_' ∧ d.digitChar ≠ 'p' ∧ d.digitChar ≠ 'P' ∧ d.digitChar ≠ '.' := by
  interval_cases d <;> decide

theorem foldlM_toDigits {b : Nat} (hb : 1 < b) (hb16 : b ≤ 16) (n : Nat) : ∀ a,
    (Nat.toDigits b n).foldlM (step b) a = some (a * b ^ (Nat.toDigits b n).length + n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a
    rw [Nat.toDigits_eq_ite hb]
    by_cases h : n < b
    · simp [h, step, digitVal_digitChar (by omega : n < 16)]
    · have hm : n % b < b := Nat.mod_lt _ (by omega)
      simp only [h, ↓reduceIte, List.foldlM_append, ih (n / b) (Nat.div_lt_self (by omega) hb),
        List.length_append]
      simp [step, digitVal_digitChar (by omega : n % b < 16), hm, Option.bind, pow_succ]
      have h2 := Nat.div_add_mod n b
      generalize b ^ (b.toDigits (n / b)).length = X
      rw [Nat.add_mul, Nat.add_assoc, Nat.mul_comm (n / b) b, h2, Nat.mul_assoc]

theorem foldlM_zeros {b : Nat} (hb : 0 < b) (k : Nat) : ∀ a,
    (List.replicate k '0').foldlM (step b) a = some (a * b ^ k) := by
  induction k with
  | zero => intro a; simp
  | succ k ih =>
    intro a
    rw [List.replicate_succ', List.foldlM_append, ih]
    simp [step, Literal.digitVal, hb, pow_succ]
    ring

theorem splitAt_of (p : Char → Bool) (L R : List Char) (c : Char)
    (hL : ∀ x ∈ L, p x = false) (hc : p c = true) :
    Literal.splitAt p (L ++ c :: R) = (L, some R) := by
  have ht : (L ++ c :: R).takeWhile (fun x => !p x) = L ∧
      (L ++ c :: R).dropWhile (fun x => !p x) = c :: R := by
    induction L with
    | nil => simp [hc]
    | cons x L ih =>
      have hx := hL x (by simp)
      have := ih (fun y hy => hL y (by simp [hy]))
      simp [hx, this.1, this.2]
  simp [Literal.splitAt, ht.1, ht.2]

theorem digits_eq_foldlM (b : Nat) (L : List Char) (hL : ∀ c ∈ L, c ≠ '_') (hne : L ≠ []) :
    Literal.digits b L = L.foldlM (step b) 0 := by
  have hf : L.filter (· != '_') = L := by
    rw [List.filter_eq_self]; intro c hc; simpa using hL c hc
  simp only [Literal.digits, hf]
  simp [List.isEmpty_iff, hne]
  rfl

theorem noUnderscore_toDigits {b : Nat} (hb : 1 < b) (hb16 : b ≤ 16) (n : Nat) :
    ∀ c ∈ Nat.toDigits b n, c ≠ '_' := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := digL_toDigits hb n c hc
  exact (digitChar_props (by omega)).1

theorem digits_toDigits {b : Nat} (hb : 1 < b) (hb16 : b ≤ 16) (n : Nat) :
    Literal.digits b (Nat.toDigits b n) = some n := by
  rw [digits_eq_foldlM b _ (noUnderscore_toDigits hb hb16 n) Nat.toDigits_ne_nil,
    foldlM_toDigits hb hb16]
  simp

theorem expo_repr (k : Int) :
    Literal.expo (if k < 0 then k.repr.toList else '+' :: k.repr.toList) = some k := by
  by_cases hk : k < 0
  · simp only [hk, ↓reduceIte, Int.repr_eq_ite, show ¬ (0 ≤ k) by omega, String.toList_append,
      Nat.toList_repr]
    simp [Literal.expo, digits_toDigits (by decide : 1 < 10) (by decide : 10 ≤ 16)]
    omega
  · simp only [hk, ↓reduceIte, Int.repr_eq_ite, show (0 ≤ k) by omega, Nat.toList_repr]
    simp [Literal.expo, digits_toDigits (by decide : 1 < 10) (by decide : 10 ≤ 16)]
    omega

theorem hexDigits_toList (w n : Nat) : (Decompile.Convert.hexDigits w n).toList =
    List.replicate (w - (Nat.toDigits 16 n).length) '0' ++ Nat.toDigits 16 n := by
  simp [Decompile.Convert.hexDigits]

theorem hexDigits6_length (n : Nat) (hn : n < 16 ^ 6) :
    (Decompile.Convert.hexDigits 6 n).toList.length = 6 := by
  have := length_toDigits_le (by decide : 1 < 16) n 6 (by decide) hn
  rw [hexDigits_toList]; simp; omega

theorem digL_hexDigits (w n : Nat) : DigL 16 (Decompile.Convert.hexDigits w n).toList := by
  rw [hexDigits_toList]
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact ⟨0, by decide, (List.eq_of_mem_replicate hc).trans rfl⟩
  · exact digL_toDigits (by decide) n c hc

/-- `digits 16` of a lead digit followed by the six-digit pad of `n`. -/
theorem digits_lead_hex6 (d n : Nat) (hd : d < 16) (hn : n < 16 ^ 6) :
    Literal.digits 16 (d.digitChar :: (Decompile.Convert.hexDigits 6 n).toList) =
      some (d * 16 ^ 6 + n) := by
  have hlen := length_toDigits_le (by decide : 1 < 16) n 6 (by decide) hn
  rw [digits_eq_foldlM]
  · rw [hexDigits_toList, List.foldlM_cons]
    simp only [step, digitVal_digitChar hd, Option.bind_some, hd, ↓reduceIte]
    simp only [List.foldlM_append, foldlM_zeros (by decide : 0 < 16),
      foldlM_toDigits (by decide : 1 < 16) (by decide : 16 ≤ 16)]
    show some ((0 * 16 + d) * 16 ^ (6 - (Nat.toDigits 16 n).length) *
      16 ^ (Nat.toDigits 16 n).length + n) = _
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hlen]
    simp
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact (digitChar_props hd).1
    · obtain ⟨e, he, rfl⟩ := digL_hexDigits 6 n c hc
      exact (digitChar_props he).1
  · simp

theorem finiteParts_hex (s : String) (d n : Nat) (hd : d < 16) (hn : n < 16 ^ 6)
    (X : List Char) (k : Int)
    (hs : s.toList = '0' :: 'x' :: d.digitChar :: '.' ::
      ((Decompile.Convert.hexDigits 6 n).toList ++ 'p' :: X))
    (hX : Literal.expo X = some k) :
    Literal.finiteParts s = some (d * 16 ^ 6 + n, 2, k - 24) := by
  have hF := digL_hexDigits 6 n
  have hlen := hexDigits6_length n hn
  generalize hFL : (Decompile.Convert.hexDigits 6 n).toList = F at hs hF hlen
  have hdig := digits_lead_hex6 d n hd hn
  rw [hFL] at hdig
  have h1 : Literal.splitAt (fun c => c == 'p' || c == 'P') (d.digitChar :: '.' :: (F ++ 'p' :: X)) =
      (d.digitChar :: '.' :: F, some X) := by
    have := splitAt_of (fun c => c == 'p' || c == 'P') (d.digitChar :: '.' :: F) X 'p' ?_ (by decide)
    · simpa using this
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · have := digitChar_props hd; simp [this.2.1, this.2.2.1]
      rcases List.mem_cons.mp hx with rfl | hx
      · decide
      · obtain ⟨e, he, rfl⟩ := hF x hx
        have := digitChar_props he; simp [this.2.1, this.2.2.1]
  have h2 : Literal.splitAt (· == '.') (d.digitChar :: '.' :: F) = ([d.digitChar], some F) := by
    have := splitAt_of (· == '.') [d.digitChar] F '.' ?_ (by decide)
    · simp at this; exact this
    · intro x hx
      simp at hx; subst hx
      have := digitChar_props hd; simp [this.2.2.2]
  have hf1 : F.filter (· != '_') = F := by
    rw [List.filter_eq_self]; intro c hc
    obtain ⟨e, he, rfl⟩ := hF c hc
    simp [(digitChar_props he).1]
  have hf2 : [d.digitChar].filter (· != '_') = [d.digitChar] := by
    simp [(digitChar_props hd).1]
  unfold Literal.finiteParts
  rw [hs]
  simp only [h1, h2, Option.getD_some, hf1, hf2, List.singleton_append, hdig, hX, hlen]
  simp [HOrElse.hOrElse, OrElse.orElse, Option.orElse]

theorem isFloat32_of_parts (s : String) (m : Nat) (e : Int)
    (h0 : s.toList.take 2 = ['0', 'x'])
    (hp : Literal.finiteParts s = some (m, 2, e)) (hm0 : m ≠ 0) (he : e ≤ 103)
    (hm : m ≤ 2 ^ 25 - 2) : Literal.isFloat32 s = true := by
  have hinf : s ≠ "inf" := by rintro rfl; simp at h0
  have hnan : s ≠ "nan" := by rintro rfl; simp at h0
  have hsw : s.startsWith "nan:0x" = false := by
    rw [String.startsWith_string_eq_false_iff]
    intro ⟨t, ht⟩
    have := congrArg (List.take 2) ht
    rw [h0] at this; simp at this
  have hor : (s == "inf" || s == "nan") = false := by simp [hinf, hnan]
  unfold Literal.isFloat32
  rw [hor, hsw, hp]
  simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hm0]
  simp only [show ¬ e > 200 by omega, ↓reduceIte]
  by_cases hle : e ≤ 0
  · have : m < Literal.f32Limit := by
      simp only [Literal.f32Limit]; omega
    simp [hle, this]
  · simp only [show ¬ e ≤ 0 by omega, decide_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, Literal.scaled, show e ≥ 0 by omega]
    simp only [Literal.f32Limit, Nat.mul_one, decide_eq_true_eq]
    have hk : e.toNat ≤ 103 := by omega
    calc m * 2 ^ e.toNat ≤ (2 ^ 25 - 2) * 2 ^ 103 :=
          Nat.mul_le_mul hm (Nat.pow_le_pow_right (by decide) hk)
      _ < 2 ^ 128 - 2 ^ 103 := by norm_num

theorem floatMag_f32_normal (b : BitVec 32) (he0 : 0 < b.toNat / 2 ^ 23 % 2 ^ 8)
    (he1 : b.toNat / 2 ^ 23 % 2 ^ 8 < 255) :
    floatMag 8 23 b.toNat = "0x1." ++ Decompile.Convert.hexDigits 6 (b.toNat % 2 ^ 23 * 2) ++
      (let k : Int := ((b.toNat / 2 ^ 23 % 2 ^ 8 : Nat) : Int) - 127
       if k < 0 then "p" ++ k.repr else "p+" ++ k.repr) := by
  norm_num at he0 he1 ⊢
  have hE : b.toNat % 2147483648 / 8388608 % 256 = b.toNat / 8388608 % 256 := by omega
  have hM : b.toNat % 2147483648 % 8388608 = b.toNat % 8388608 := by omega
  simp only [floatMag, Decompile.Convert.floatMagnitude]
  norm_num [hE, hM, show b.toNat / 8388608 % 256 ≠ 255 by omega,
    show b.toNat / 8388608 % 256 ≠ 0 by omega]
  rfl

theorem floatMag_f32_subnormal (b : BitVec 32) (he : b.toNat / 2 ^ 23 % 2 ^ 8 = 0)
    (hm : b.toNat % 2 ^ 23 ≠ 0) :
    floatMag 8 23 b.toNat = "0x0." ++ Decompile.Convert.hexDigits 6 (b.toNat % 2 ^ 23 * 2) ++
      ("p" ++ (-126 : Int).repr) := by
  norm_num at he hm ⊢
  have hE : b.toNat % 2147483648 / 8388608 % 256 = 0 := by omega
  have hM : b.toNat % 2147483648 % 8388608 = b.toNat % 8388608 := by omega
  simp only [floatMag, Decompile.Convert.floatMagnitude]
  norm_num [hE, hM, hm]
  rfl

theorem floatType_f32_normal (b : BitVec 32) (he0 : 0 < b.toNat / 2 ^ 23 % 2 ^ 8)
    (he1 : b.toNat / 2 ^ 23 % 2 ^ 8 < 255) :
    Literal.floatType (floatMag 8 23 b.toNat) = .float := by
  rw [floatMag_f32_normal b he0 he1]
  generalize hk : ((b.toNat / 2 ^ 23 % 2 ^ 8 : Nat) : Int) - 127 = k
  have hkle : k ≤ 127 := by omega
  have hM : b.toNat % 2 ^ 23 * 2 < 16 ^ 6 := by
    have := Nat.mod_lt b.toNat (by decide : 0 < 2 ^ 23); norm_num at this ⊢; omega
  have hX := expo_repr k
  have hs : ("0x1." ++ Decompile.Convert.hexDigits 6 (b.toNat % 2 ^ 23 * 2) ++
      (if k < 0 then "p" ++ k.repr else "p+" ++ k.repr)).toList =
      '0' :: 'x' :: (1 : Nat).digitChar :: '.' ::
        ((Decompile.Convert.hexDigits 6 (b.toNat % 2 ^ 23 * 2)).toList ++
          'p' :: (if k < 0 then k.repr.toList else '+' :: k.repr.toList)) := by
    by_cases h : k < 0 <;> simp [h, Nat.digitChar]
  have hp := finiteParts_hex _ 1 _ (by decide) hM _ k hs hX
  have hf := isFloat32_of_parts _ _ _ (by rw [hs]; rfl) hp (by omega) (by omega) (by
    have := Nat.mod_lt b.toNat (by decide : 0 < 2 ^ 23); norm_num at this ⊢; omega)
  simp only [Literal.floatType, hf, ↓reduceIte]

theorem floatType_f32_subnormal (b : BitVec 32) (he : b.toNat / 2 ^ 23 % 2 ^ 8 = 0)
    (hm : b.toNat % 2 ^ 23 ≠ 0) :
    Literal.floatType (floatMag 8 23 b.toNat) = .float := by
  rw [floatMag_f32_subnormal b he hm]
  have hM : b.toNat % 2 ^ 23 * 2 < 16 ^ 6 := by
    have := Nat.mod_lt b.toNat (by decide : 0 < 2 ^ 23); norm_num at this ⊢; omega
  have hX := expo_repr (-126)
  simp only [show (-126 : Int) < 0 by decide, ↓reduceIte] at hX
  have hs : ("0x0." ++ Decompile.Convert.hexDigits 6 (b.toNat % 2 ^ 23 * 2) ++
      ("p" ++ (-126 : Int).repr)).toList =
      '0' :: 'x' :: (0 : Nat).digitChar :: '.' ::
        ((Decompile.Convert.hexDigits 6 (b.toNat % 2 ^ 23 * 2)).toList ++
          'p' :: (-126 : Int).repr.toList) := by
    simp [Nat.digitChar]
  have hp := finiteParts_hex _ 0 _ (by decide) hM _ _ hs hX
  have hf := isFloat32_of_parts _ _ _ (by rw [hs]; rfl) hp (by omega) (by decide) (by
    have := Nat.mod_lt b.toNat (by decide : 0 < 2 ^ 23); norm_num at this ⊢; omega)
  simp only [Literal.floatType, hf, ↓reduceIte]


theorem floatType_f32 (b : BitVec 32) : Literal.floatType (floatMag 8 23 b.toNat) = .float := by
  have hlt : b.toNat / 2 ^ 23 % 2 ^ 8 < 2 ^ 8 := Nat.mod_lt _ (by decide)
  by_cases h255 : b.toNat / 2 ^ 23 % 2 ^ 8 = 255
  · by_cases hm : b.toNat % 2 ^ 23 = 0
    · exact F32Classifier.floatType_f32_inf b h255 hm
    · exact F32Classifier.floatType_f32_nan b h255 hm
  · by_cases h0 : b.toNat / 2 ^ 23 % 2 ^ 8 = 0
    · by_cases hm : b.toNat % 2 ^ 23 = 0
      · exact F32Classifier.floatType_f32_zero b h0 hm
      · exact floatType_f32_subnormal b h0 hm
    · exact floatType_f32_normal b (by omega) (by norm_num at hlt h255 ⊢; omega)

theorem elabWith_lowerWith_f32Cast_bits (refs : List (String × String × Bool))
    (lanes : List Lower.LowerLane) (env : ModuleEnv) (st : State) (info : TypeInfo)
    (lst : Lower.LState) (b : BitVec 32) (lo : Loc) (hl : Hints) (lc : Loc) (hc : Hints)
    (hs : st.store = { nodes := #[.root (.valtype ⟨.f32, none⟩)] })
    (hhl : Lower.Hints.isEmpty hl = true) (hhc : Lower.Hints.isEmpty hc = true) :
    ∃ j st', ((elabWith (configWith refs false)
        (F32CastDispatch.f32CastAt (floatMag 8 23 b.toNat) lo hl lc hc)).run env).run st =
        .ok (j, st') ∧
      ((Lower.lowerWith lanes j).run { store := st'.store, info := info }).run lst =
        .ok ([.const (.f32 (floatMag 8 23 b.toNat))], lst) :=
  F32CastLower.elabWith_lowerWith_f32Cast refs lanes env st info lst _ lo hl lc hc
    (floatType_f32 b) hs hhl hhc

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32ClassifierFinite
