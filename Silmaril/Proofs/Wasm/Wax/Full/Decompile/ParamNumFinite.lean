module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamNumNonfinite
public import Silmaril.Wasm.Text.MagBits.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Literal
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumZero.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumNonfinite.Thms

@[expose] public section

/-! # Proofs: finite decompiled float literals read back as their exact bits

The decompiler spells a finite nonzero float as `0x1.<frac>p±k` (normal) or `0x0.<frac>p-k`
(subnormal), with `frac = hexDigits D (man · 2^(4D - m))` a fixed-width hexadecimal fraction
(`D = (m + 3) / 4`). This file reads that spelling back through the production reader
`Tools.Wast.floatLitFast?`:

* `fmag_hex`: the reader's magnitude parser (`fmagFast?`) returns `.hex (h · 16^D + F) (k - 4D)`
  for `0x h . frac p ± k`. Its candidate lists are computed up to the first match: the decimal and
  `.`-final candidates are empty, and the split at the `.` is the first fractional candidate;
* `mag_finite`: the production `floatMag` of a finite nonzero pattern, as characters;
* `floatLitFast_finite_core`: the reader returns the sign and `magBits` of `.hex (h · 16^D + F)
  (k - 4D)`;
* `magBits_fields`: that `magBits` is the exponent and fraction fields, through the
  printer-independent `Text.magBits_hex_normal` (`h = 1`) and `_subnormal` (`h = 0`) of
  `Wasm.Text.MagBits`, with the scale factors `2^0` and `2^(4D - m)` of this spelling;
* `floatLitFast_finite`: so the reader returns exactly the pattern (`bits_fields`);
* `floatLitFast_all`: with the signed-zero and non-finite headers, every pattern.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumFinite

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm Silmaril.Wasm.Text Silmaril.Wasm.Text.ValuesExamples
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat

/-! ## Hexadecimal digit strings -/

theorem isHex_digitChar {k : Nat} (hk : k < 16) : isHex (Nat.digitChar k) = true := by
  simpa [isHex] using (NumNonfinite.hexDigit_facts k hk).1

theorem mem_toDigits16 : ∀ (n : Nat) {c : Char}, c ∈ Nat.toDigits 16 n →
    isHex c = true ∧ c ≠ '_'
  | n, c, hc => by
    rw [Nat.toDigits_eq_ite (by decide)] at hc
    split at hc
    · rename_i h
      simp only [List.mem_singleton] at hc; subst hc
      exact ⟨isHex_digitChar h, by intro e; have := isHex_digitChar h; rw [e] at this; cases this⟩
    · rcases List.mem_append.mp hc with hc | hc
      · exact mem_toDigits16 (n / 16) hc
      · simp only [List.mem_singleton] at hc; subst hc
        have h := Nat.mod_lt n (show 16 > 0 by decide)
        exact ⟨isHex_digitChar h, by intro e; have := isHex_digitChar h; rw [e] at this; cases this⟩
  decreasing_by omega

theorem toDigits16_length : ∀ {n D : Nat}, 1 ≤ D → n < 16 ^ D → (Nat.toDigits 16 n).length ≤ D
  | n, D, hD, hn => by
    rw [Nat.toDigits_eq_ite (by decide)]
    split
    · simpa using hD
    · rename_i h
      obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
      have hD' : 1 ≤ D' := by
        rcases Nat.eq_zero_or_pos D' with h0 | h0
        · subst h0; simp at hn; omega
        · exact h0
      have : n / 16 < 16 ^ D' := by rw [Nat.pow_succ] at hn; omega
      have ih := toDigits16_length hD' this
      simp; omega
  decreasing_by omega

theorem digitsGo_zeros : ∀ (z : Nat) (r : Chars),
    digitsGo 16 isHex hexVal 0 (List.replicate z '0' ++ r) = digitsGo 16 isHex hexVal 0 r
  | 0, _ => rfl
  | z + 1, r => by
    rw [List.replicate_succ, List.cons_append, digitsGo.eq_def]
    simp only [show ('0' = '_') = False by decide,
      show isHex '0' = true by decide, ↓reduceIte, show hexVal '0' = 0 by decide, Nat.mul_zero,
      Nat.add_zero]
    exact digitsGo_zeros z r

theorem hexNumVal_pad (z : Nat) {d : Char} {r : Chars} (hd : isHex d = true) (hu : d ≠ '_') :
    hexNumVal? (List.replicate z '0' ++ d :: r) = hexNumVal? (d :: r) := by
  cases z with
  | zero => rfl
  | succ z =>
    rw [List.replicate_succ, List.cons_append]
    simp only [hexNumVal?, digitsVal?, show isHex '0' = true by decide, ↓reduceIte,
      show hexVal '0' = 0 by decide, hd]
    rw [digitsGo_zeros, digitsGo.eq_def]
    simp only [hu, hd, ↓reduceIte, Nat.mul_zero, Nat.zero_add]

theorem hexDigits_val (w v : Nat) :
    hexNumVal? (Decompile.Convert.hexDigits w v).toList = some v := by
  unfold Decompile.Convert.hexDigits
  simp only [String.toList_append, String.toList_ofList]
  obtain ⟨d, r, hdr⟩ : ∃ d r, Nat.toDigits 16 v = d :: r := by
    cases h : Nat.toDigits 16 v with
    | nil => exact absurd h Nat.toDigits_ne_nil
    | cons d r => exact ⟨d, r, rfl⟩
  have hd := mem_toDigits16 v (c := d) (by rw [hdr]; simp)
  rw [hdr, hexNumVal_pad _ hd.1 hd.2, ← hdr]
  exact hexNum_iff.mp (NumNonfinite.hexNum_toDigits v)

theorem hexDigits_chars (w v : Nat) :
    ∀ c ∈ (Decompile.Convert.hexDigits w v).toList, isHex c = true ∧ c ≠ '_' := by
  unfold Decompile.Convert.hexDigits
  simp only [String.toList_append, String.toList_ofList]
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · rw [(List.mem_replicate.mp hc).2]; decide
  · exact mem_toDigits16 v hc

theorem hexDigits_length {w v : Nat} (hw : 1 ≤ w) (hv : v < 16 ^ w) :
    (Decompile.Convert.hexDigits w v).toList.length = w := by
  have := toDigits16_length hw hv
  unfold Decompile.Convert.hexDigits
  simp only [String.toList_append, String.toList_ofList, List.length_append,
    List.length_replicate, String.length_ofList]
  omega

theorem digitCount_of {cs : Chars} (h : ∀ c ∈ cs, c ≠ '_') : digitCount cs = cs.length := by
  unfold digitCount
  rw [List.filter_eq_self.mpr (fun c hc => by simpa using h c hc)]

/-! ## The reader's candidates, up to the first match -/

theorem splits_cons2 {α : Type} (a b : α) (r : List α) :
    ∃ rest, splits (a :: b :: r) = ([], a :: b :: r) :: ([a], b :: r) :: rest := by
  refine ⟨((List.range (r.length + 1)).map fun i => ((a :: b :: r).take (i + 2),
    (a :: b :: r).drop (i + 2))), ?_⟩
  unfold splits
  rw [show (a :: b :: r).length + 1 = (r.length + 1) + 1 + 1 by simp,
    List.range_succ_eq_map, List.range_succ_eq_map]
  simp [List.map_map, Function.comp_def]

theorem hexNum_single {h : Char} (hh : isHex h = true) : hexNumVal? [h] = some (hexVal h) := by
  simp [hexNumVal?, digitsVal?, hh, digitsGo]

theorem not_hex_dot : isHex '.' = false := by decide

theorem mant_head {h : Char} {fr : Chars} {F : Nat} (hh : isHex h = true)
    (hfr0 : fr ≠ []) (hfr : ∀ c ∈ fr, isHex c = true ∧ c ≠ '_') (hF : hexNumVal? fr = some F) :
    (mantCands true (h :: '.' :: fr)).head? = some (hexVal h * 16 ^ fr.length + F, fr.length) := by
  have h1 : radixVal? true (h :: '.' :: fr) = none := by
    simp only [radixVal?, ↓reduceIte, hexNumVal?, digitsVal?, hh]
    rw [digitsGo.eq_def]
    simp [show ('.' = '_') = False by decide, not_hex_dot]
  have h2 : ((splits (h :: '.' :: fr)).flatMap fun p =>
      if p.2 = ['.'] then (radixVal? true p.1).toList.map (·, 0) else []) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro p hp
    split
    swap; · rfl
    rename_i e
    exfalso
    have hp' := mem_splits.mp hp
    rw [e] at hp'
    have hl : (h :: '.' :: fr).getLast? = some '.' := by rw [hp']; simp
    obtain ⟨x, hx⟩ : ∃ x, fr.getLast? = some x := by
      cases hfl : fr.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hfl) hfr0
      | some x => exact ⟨x, rfl⟩
    have hmem : x ∈ fr := List.mem_of_getLast? hx
    have : (h :: '.' :: fr).getLast? = some x := by
      rw [List.getLast?_cons_cons, List.getLast?_cons]
      simp [hx]
    rw [this] at hl
    cases hl
    have hx' := (hfr _ hmem).1
    rw [not_hex_dot] at hx'
    cases hx'
  obtain ⟨rest, hrest⟩ := splits_cons2 h '.' fr
  have hdc : digitCount fr = fr.length := digitCount_of (fun c hc => (hfr c hc).2)
  have hne : h ≠ '.' := by rintro rfl; rw [not_hex_dot] at hh; cases hh
  unfold mantCands
  rw [h1, h2, hrest]
  simp [hne, radixVal?, hexNum_single hh, hF, hdc]

theorem exp_head {sg : Char} {E : Chars} {n : Nat} (hsg : sg = '+' ∨ sg = '-')
    (hE0 : E ≠ []) (hn : numVal? E = some n) :
    (expCands true ('p' :: sg :: E)).head? =
      some ((if sg = '-' then -1 else 1) * (n : Int)) := by
  obtain ⟨e0, er, rfl⟩ : ∃ e0 er, E = e0 :: er := by
    cases E with
    | nil => exact absurd rfl hE0
    | cons a b => exact ⟨a, b, rfl⟩
  obtain ⟨rest, hrest⟩ := splits_cons2 sg e0 er
  have hs : numVal? (sg :: e0 :: er) = none := by
    rcases hsg with rfl | rfl <;> simp [numVal?, digitsVal?, isDec]
  unfold expCands
  simp only [show MarkOk true 'p' from Or.inl ⟨rfl, Or.inl rfl⟩, ↓reduceIte]
  rw [hrest]
  rcases hsg with rfl | rfl <;> simp [signCands, hs, hn]

theorem not_mark_of_hex {c : Char} (h : isHex c = true) : (!(c == 'p' || c == 'P')) = true := by
  cases hp : (c == 'p' || c == 'P')
  · rfl
  · simp only [Bool.or_eq_true, beq_iff_eq] at hp
    rcases hp with rfl | rfl <;> exact absurd h (by decide)

/-- **The reader's magnitude** of `0x h . frac p ± E`. -/
theorem fmag_hex {h sg : Char} {fr E : Chars} {F n : Nat} (hh : isHex h = true)
    (hfr0 : fr ≠ []) (hfr : ∀ c ∈ fr, isHex c = true ∧ c ≠ '_') (hF : hexNumVal? fr = some F)
    (hsg : sg = '+' ∨ sg = '-') (hE0 : E ≠ []) (hn : numVal? E = some n) :
    Tools.Wast.fmagFast? ('0' :: 'x' :: h :: '.' :: (fr ++ 'p' :: sg :: E)) =
      some (.hex (hexVal h * 16 ^ fr.length + F)
        ((if sg = '-' then -1 else 1) * (n : Int) - 4 * fr.length)) := by
  have hall : ∀ c ∈ h :: '.' :: fr, (!(c == 'p' || c == 'P')) = true := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact not_mark_of_hex hh
    rcases List.mem_cons.mp hc with rfl | hc
    · decide
    · exact not_mark_of_hex (hfr c hc).1
  have hsplit : h :: '.' :: (fr ++ 'p' :: sg :: E) = (h :: '.' :: fr) ++ 'p' :: sg :: E := by simp
  have htw : ((h :: '.' :: (fr ++ 'p' :: sg :: E)).takeWhile fun c => !(c == 'p' || c == 'P'))
      = h :: '.' :: fr := by
    rw [hsplit, List.takeWhile_append_of_pos (p := fun c => !(c == 'p' || c == 'P')) hall]
    simp
  have hdw : ((h :: '.' :: (fr ++ 'p' :: sg :: E)).dropWhile fun c => !(c == 'p' || c == 'P'))
      = 'p' :: sg :: E := by
    rw [hsplit, List.dropWhile_append_of_pos (p := fun c => !(c == 'p' || c == 'P')) hall]
    simp
  unfold Tools.Wast.fmagFast?
  simp only [List.drop_succ_cons, List.drop_zero, htw, hdw, mant_head hh hfr0 hfr hF,
    exp_head hsg hE0 hn]
  simp

/-! ## The emitted spelling of a finite nonzero pattern -/

@[simp] theorem toStr (s : String) : toString s = s := rfl

theorem pexp_val (k : Int) :
    (if k < 0 then "p" ++ toString k else "p+" ++ toString k).toList =
      'p' :: (if k < 0 then '-' else '+') :: (toString k.natAbs).toList := by
  cases k with
  | ofNat n =>
    have : ¬ ((n : Int) < 0) := by omega
    simp [this, Int.toString_eq_repr, Int.repr_eq_ite, String.toList_append, Nat.toList_repr]
  | negSucc n =>
    simp [Int.negSucc_lt_zero, Int.toString_eq_repr, Int.repr_eq_ite]

theorem sign_natAbs (k : Int) :
    (if (if k < 0 then '-' else '+') = '-' then -1 else 1) * (k.natAbs : Int) = k := by
  rcases Int.natAbs_eq k with h | h
  · by_cases hk : k < 0
    · omega
    · simp only [hk, ↓reduceIte, show ('+' = '-') = False by decide, Int.one_mul]
      exact h.symm
  · by_cases hk : k < 0
    · simp only [hk, ↓reduceIte]
      rw [h]; simp
    · have : k = 0 := by omega
      subst this; simp

theorem numVal_repr (n : Nat) : numVal? (toString n).toList = some n :=
  num_iff.mp (by simpa [Nat.toList_repr] using Literal.num_toDigits n)

theorem repr_ne_nil (n : Nat) : (toString n).toList ≠ [] := by
  simp [Nat.toList_repr]

/-- The fields of a pattern: the exponent field and the fraction, read off the bits without the
sign. -/
theorem fields (e m x : Nat) :
    x % 2 ^ (e + m) / 2 ^ m % 2 ^ e = x / 2 ^ m % 2 ^ e ∧
      x % 2 ^ (e + m) % 2 ^ m = x % 2 ^ m := by
  refine ⟨?_, Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 (by omega))⟩
  rw [show 2 ^ (e + m) = 2 ^ m * 2 ^ e by rw [Nat.pow_add, Nat.mul_comm],
    Nat.mod_mul_right_div_self, Nat.mod_mod]

/-- The decompiler's magnitude of a finite nonzero pattern: `0x` and the leading digit (`1` for
a normal, `0` for a subnormal), then `.`, the fixed-width fraction, `p` and the exponent. -/
theorem mag_finite (e m x : Nat) (hX : x / 2 ^ m % 2 ^ e ≠ 2 ^ e - 1)
    (hnz : x / 2 ^ m % 2 ^ e ≠ 0 ∨ x % 2 ^ m ≠ 0) :
    (floatMag e m x).toList = '0' :: 'x' ::
      (if x / 2 ^ m % 2 ^ e = 0 then '0' else '1') :: '.' ::
      ((Decompile.Convert.hexDigits ((m + 3) / 4)
          (x % 2 ^ m * 2 ^ (4 * ((m + 3) / 4) - m))).toList ++
        'p' :: (if (if x / 2 ^ m % 2 ^ e = 0 then (1 : Int) else (x / 2 ^ m % 2 ^ e : Nat)) -
            (2 ^ (e - 1) - 1 : Int) < 0 then '-' else '+') ::
          (toString ((if x / 2 ^ m % 2 ^ e = 0 then (1 : Int) else (x / 2 ^ m % 2 ^ e : Nat)) -
            (2 ^ (e - 1) - 1 : Int)).natAbs).toList) := by
  obtain ⟨hf1, hf2⟩ := fields e m x
  unfold floatMag Decompile.Convert.floatMagnitude
  simp only [hf1, hf2]
  generalize x / 2 ^ m % 2 ^ e = X at hX hnz ⊢
  generalize x % 2 ^ m = M at hnz ⊢
  have hXb : (X == 2 ^ e - 1) = false := by simpa using hX
  by_cases hX0 : X = 0
  · subst hX0
    have hM : M ≠ 0 := by omega
    have hMb : (M == 0) = false := by simpa using hM
    simp only [hXb, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hMb, String.toList_append,
      toStr]
    rw [pexp_val]
    simp
  · have hX0b : (X == 0) = false := by simpa using hX0
    simp only [hXb, Bool.false_eq_true, ↓reduceIte, hX0b, String.toList_append, toStr, hX0]
    rw [pexp_val]
    simp

/-! ## Reading a finite nonzero pattern back -/

theorem signSplit_zero (r : Chars) : Tools.Wast.signSplit ('0' :: r) = ([], '0' :: r) := rfl

theorem signSplit_minus (r : Chars) : Tools.Wast.signSplit ('-' :: r) = (['-'], r) := rfl

section Finite

variable (t : FloatType) (b : BitVec t.width)

/-- The width facts used below. -/
theorem width_facts : 1 ≤ (signifBits t + 3) / 4 ∧ signifBits t ≤ 4 * ((signifBits t + 3) / 4) ∧
    2 ≤ exponBits t := by
  cases t <;> decide

/-- **The reader on a finite nonzero pattern**: the sign, and `magBits` of the hexadecimal value
the spelling denotes exactly. -/
theorem floatLitFast_finite_core
    (hX : b.toNat / 2 ^ signifBits t % 2 ^ exponBits t ≠ 2 ^ exponBits t - 1)
    (hnz : b.toNat / 2 ^ signifBits t % 2 ^ exponBits t ≠ 0 ∨ b.toNat % 2 ^ signifBits t ≠ 0) :
    Tools.Wast.floatLitFast? t (signedText (floatNeg (exponBits t) (signifBits t) b.toNat)
      (floatMag (exponBits t) (signifBits t) b.toNat)) =
      (magBits t (.hex
        ((if b.toNat / 2 ^ signifBits t % 2 ^ exponBits t = 0 then 0 else 1) *
            16 ^ ((signifBits t + 3) / 4) +
          b.toNat % 2 ^ signifBits t * 2 ^ (4 * ((signifBits t + 3) / 4) - signifBits t))
        (((if b.toNat / 2 ^ signifBits t % 2 ^ exponBits t = 0 then (1 : Int)
            else (b.toNat / 2 ^ signifBits t % 2 ^ exponBits t : Nat)) -
          (2 ^ (exponBits t - 1) - 1 : Int)) - 4 * (((signifBits t + 3) / 4 : Nat) : Int)))).map
        fun n =>
        BitVec.ofNat t.width
          (if floatNeg (exponBits t) (signifBits t) b.toNat then n + 2 ^ (t.width - 1) else n) := by
  obtain ⟨hD1, hDm, -⟩ := width_facts t
  have hmag := mag_finite (exponBits t) (signifBits t) b.toNat hX hnz
  generalize hXv : b.toNat / 2 ^ signifBits t % 2 ^ exponBits t = X at hmag ⊢
  generalize hMv : b.toNat % 2 ^ signifBits t = M at hmag ⊢
  generalize hDv : (signifBits t + 3) / 4 = D at hmag hD1 hDm ⊢
  have hMlt : M < 2 ^ signifBits t := by rw [← hMv]; exact Nat.mod_lt _ (by positivity)
  have hFlt : M * 2 ^ (4 * D - signifBits t) < 16 ^ D := by
    rw [show (16 : Nat) ^ D = 2 ^ signifBits t * 2 ^ (4 * D - signifBits t) by
      rw [← Nat.pow_add, show signifBits t + (4 * D - signifBits t) = 4 * D by omega, Nat.pow_mul]]
    exact Nat.mul_lt_mul_of_pos_right hMlt (by positivity)
  generalize hk : (if X = 0 then (1 : Int) else (X : Int)) - (2 ^ (exponBits t - 1) - 1 : Int) = k
    at hmag ⊢
  generalize hfr : (Decompile.Convert.hexDigits D (M * 2 ^ (4 * D - signifBits t))).toList = fr
    at hmag
  have hfrv : hexNumVal? fr = some (M * 2 ^ (4 * D - signifBits t)) := by
    rw [← hfr]; exact hexDigits_val _ _
  have hfrc : ∀ c ∈ fr, isHex c = true ∧ c ≠ '_' := by rw [← hfr]; exact hexDigits_chars _ _
  have hfrl : fr.length = D := by rw [← hfr]; exact hexDigits_length hD1 hFlt
  have hfr0 : fr ≠ [] := by intro h0; rw [h0] at hfrl; simp at hfrl; omega
  have hlead : isHex (if X = 0 then '0' else '1') = true := by split <;> decide
  have hleadv : hexVal (if X = 0 then '0' else '1') = if X = 0 then 0 else 1 := by
    split <;> decide
  have hsg : (if k < 0 then '-' else '+') = '+' ∨ (if k < 0 then '-' else '+') = '-' := by
    split <;> simp
  have hfm := fmag_hex hlead hfr0 hfrc hfrv hsg (repr_ne_nil k.natAbs) (numVal_repr k.natAbs)
  rw [hleadv, hfrl, sign_natAbs] at hfm
  unfold Tools.Wast.floatLitFast?
  cases hneg : floatNeg (exponBits t) (signifBits t) b.toNat
  · have hs : (signedText false (floatMag (exponBits t) (signifBits t) b.toNat)).toList =
        (floatMag (exponBits t) (signifBits t) b.toNat).toList := rfl
    rw [hs, hmag]
    simp only [signSplit_zero, signCands]
    rw [hfm]
    simp
  · have hs : (signedText true (floatMag (exponBits t) (signifBits t) b.toNat)).toList =
        '-' :: (floatMag (exponBits t) (signifBits t) b.toNat).toList := by
      simp [signedText, String.toList_append]
    rw [hs, hmag]
    simp only [signSplit_minus, signCands]
    rw [hfm]
    simp

/-- `magBits` of the spelled value is the exponent and fraction fields. -/
theorem magBits_fields {X M D : Nat} {k : Int} (hDm : signifBits t ≤ 4 * D)
    (hX : X ≠ 2 ^ exponBits t - 1) (hXlt : X < 2 ^ exponBits t) (hnz : X ≠ 0 ∨ M ≠ 0)
    (hM : M < 2 ^ signifBits t)
    (hk : (if X = 0 then (1 : Int) else (X : Int)) - (2 ^ (exponBits t - 1) - 1 : Int) = k) :
    magBits t (.hex ((if X = 0 then 0 else 1) * 16 ^ D + M * 2 ^ (4 * D - signifBits t))
      (k - 4 * ((D : Nat) : Int))) = some (X * 2 ^ signifBits t + M) := by
  have h16 : (16 : Nat) ^ D = 2 ^ signifBits t * 2 ^ (4 * D - signifBits t) := by
    rw [← Nat.pow_add, show signifBits t + (4 * D - signifBits t) = 4 * D by omega, Nat.pow_mul]
  have hb1 : 1 ≤ 2 ^ (exponBits t - 1) := Nat.one_le_two_pow
  by_cases hX0 : X = 0
  · subst hX0
    have hM0 : M ≠ 0 := by omega
    simp only [↓reduceIte, Nat.zero_mul, Nat.zero_add] at hk ⊢
    refine magBits_hex_subnormal t (a := 0) (b := 4 * D - signifBits t) hM0 hM (by simp) ?_
    obtain ⟨h1, h2, -⟩ := floatFormat_facts t
    unfold Float.Model.Format.minExponent Float.Model.Format.mantissaBits
    rw [h1, h2]
    push_cast [Int.ofNat_sub hb1, Int.ofNat_sub hDm]
    omega
  · simp only [hX0, ↓reduceIte, Nat.one_mul] at hk ⊢
    refine magBits_hex_normal t (a := 0) (b := 4 * D - signifBits t) (by omega) (by omega) hM
      (by rw [h16]; simp [Nat.add_mul]) ?_
    push_cast [Int.ofNat_sub hb1, Int.ofNat_sub hDm]
    omega

/-- The pattern is its sign, exponent and fraction fields. -/
theorem bits_fields :
    b = BitVec.ofNat t.width
      (if floatNeg (exponBits t) (signifBits t) b.toNat then
        (b.toNat / 2 ^ signifBits t % 2 ^ exponBits t) * 2 ^ signifBits t +
          b.toNat % 2 ^ signifBits t + 2 ^ (t.width - 1)
      else (b.toNat / 2 ^ signifBits t % 2 ^ exponBits t) * 2 ^ signifBits t +
          b.toNat % 2 ^ signifBits t) := by
  have hd := NumNonfinite.bits_decomp t b.toNat b.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  unfold floatNeg
  by_cases hs : (b.toNat / 2 ^ (exponBits t + signifBits t) % 2 == 1) = true
  · simp only [hs, ↓reduceIte]
    simp only [beq_iff_eq] at hs
    rw [hs, Nat.one_mul] at hd
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    simp only [beq_iff_eq] at hs
    rw [show b.toNat / 2 ^ (exponBits t + signifBits t) % 2 = 0 by omega, Nat.zero_mul,
      Nat.zero_add] at hd
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- **The reader** returns exactly the bits of a finite nonzero pattern (normal or subnormal). -/
theorem floatLitFast_finite
    (hX : b.toNat / 2 ^ signifBits t % 2 ^ exponBits t ≠ 2 ^ exponBits t - 1)
    (hnz : b.toNat / 2 ^ signifBits t % 2 ^ exponBits t ≠ 0 ∨ b.toNat % 2 ^ signifBits t ≠ 0) :
    Tools.Wast.floatLitFast? t (signedText (floatNeg (exponBits t) (signifBits t) b.toNat)
      (floatMag (exponBits t) (signifBits t) b.toNat)) = some b := by
  obtain ⟨-, hDm, -⟩ := width_facts t
  rw [floatLitFast_finite_core t b hX hnz,
    magBits_fields t hDm hX (Nat.mod_lt _ (by positivity)) hnz (Nat.mod_lt _ (by positivity))
      rfl]
  rw [Option.map_some]
  exact congrArg some (bits_fields t b).symm

/-- **The reader on every pattern**: zero, non-finite and finite nonzero patterns together. -/
theorem floatLitFast_all :
    Tools.Wast.floatLitFast? t (signedText (floatNeg (exponBits t) (signifBits t) b.toNat)
      (floatMag (exponBits t) (signifBits t) b.toNat)) = some b := by
  by_cases hX : b.toNat / 2 ^ signifBits t % 2 ^ exponBits t = 2 ^ exponBits t - 1
  · exact Wasm.Wax.Full.Decompile.Param.floatLitFast_nonfinite t b hX
  by_cases hz : b.toNat / 2 ^ signifBits t % 2 ^ exponBits t = 0 ∧ b.toNat % 2 ^ signifBits t = 0
  · refine Wasm.Wax.Full.Decompile.Param.floatLitFast_zero t b ?_
    have hlt := b.isLt
    cases t <;> simp only [exponBits, signifBits, FloatType.width] at hz hlt ⊢ <;> omega
  · exact floatLitFast_finite t b hX (by omega)

end Finite

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumFinite
