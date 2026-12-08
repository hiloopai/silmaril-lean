module

public import Silmaril.Formats.Sqlite.Jsonb.Defs

/-! # Proofs for SQLite JSONB tags, size forms, and header encoding/decoding -/

@[expose] public section

namespace Silmaril.Proofs.Formats.Sqlite.Jsonb.Header

open Silmaril.Formats.Sqlite.Jsonb

private theorem u8_toNat_ofNat (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
  simp

private theorem u8_eq_of_toNat {a b : UInt8} (h : a.toNat = b.toNat) : a = b :=
  UInt8.toNat_inj.mp h

theorem tag_ofCode_code (t : Tag) : Tag.ofCode? t.code = some t := by
  cases t <;> rfl

theorem tag_code_lt (t : Tag) : t.code < 13 := by
  cases t <;> decide

theorem tag_code_of_ofCode {c : Nat} {t : Tag} (h : Tag.ofCode? c = some t) :
    t.code = c := by
  match c with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
    simp [Tag.ofCode?] at h; subst h; rfl
  | c + 13 =>
    simp [Tag.ofCode?] at h

theorem tag_ofCode_reserved {c : Nat} (h : 13 ≤ c) : Tag.ofCode? c = none := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  simp [Tag.ofCode?]

theorem textKind_ofTag_toTag (k : TextKind) : TextKind.ofTag? k.toTag = some k := by
  cases k <;> rfl

theorem textKind_toTag_isTextKey (k : TextKind) : k.toTag.isTextKey = true := by
  cases k <;> rfl

theorem sizeForm_headerLen_bounds (form : SizeForm) :
    1 ≤ form.headerLen ∧ form.headerLen ≤ 9 := by
  cases form <;> simp [SizeForm.headerLen, SizeForm.extraBytes]

theorem sizeForm_canonical_fits {size : Nat} (h : size < 2 ^ 64) :
    (SizeForm.canonical size).fits size = true := by
  unfold SizeForm.canonical SizeForm.fits
  split_ifs <;> simp_all

theorem sizeForm_canonical_fitsSqlite3541 {size : Nat} (h : size < 2 ^ 32) :
    (SizeForm.canonical size).fitsSqlite3541 size = true := by
  unfold SizeForm.canonical SizeForm.fitsSqlite3541
  split_ifs <;> simp_all

theorem sizeForm_canonical_minimal {form : SizeForm} {size : Nat}
    (h : form.fits size = true) :
    (SizeForm.canonical size).headerLen ≤ form.headerLen := by
  cases form with
  | inline n =>
    simp only [SizeForm.fits, decide_eq_true_eq] at h
    rcases h with ⟨hn, rfl⟩
    simp [SizeForm.canonical, hn, SizeForm.headerLen, SizeForm.extraBytes]
  | u8 =>
    simp only [SizeForm.fits, decide_eq_true_eq] at h
    unfold SizeForm.canonical
    split_ifs <;> simp [SizeForm.headerLen, SizeForm.extraBytes]
  | u16 =>
    simp only [SizeForm.fits, decide_eq_true_eq] at h
    unfold SizeForm.canonical
    split_ifs <;> simp [SizeForm.headerLen, SizeForm.extraBytes]
  | u32 =>
    simp only [SizeForm.fits, decide_eq_true_eq] at h
    unfold SizeForm.canonical
    split_ifs <;> simp [SizeForm.headerLen, SizeForm.extraBytes]
  | u64 =>
    unfold SizeForm.canonical
    split_ifs <;> simp [SizeForm.headerLen, SizeForm.extraBytes]

theorem sizeForm_canonical_unique_len {form : SizeForm} {size : Nat}
    (h : form.fits size = true)
    (hlen : form.headerLen = (SizeForm.canonical size).headerLen) :
    form = SizeForm.canonical size := by
  cases form with
  | inline n =>
    simp only [SizeForm.fits, decide_eq_true_eq] at h
    rcases h with ⟨hn, rfl⟩
    simp [SizeForm.canonical, hn]
  | u8 =>
    simp only [SizeForm.fits, decide_eq_true_eq] at h
    unfold SizeForm.canonical at hlen ⊢
    split_ifs at hlen ⊢ <;> simp_all [SizeForm.headerLen, SizeForm.extraBytes]
  | u16 =>
    simp only [SizeForm.fits, decide_eq_true_eq] at h
    unfold SizeForm.canonical at hlen ⊢
    split_ifs at hlen ⊢ <;> simp_all [SizeForm.headerLen, SizeForm.extraBytes]
  | u32 =>
    simp only [SizeForm.fits, decide_eq_true_eq] at h
    unfold SizeForm.canonical at hlen ⊢
    split_ifs at hlen ⊢ <;> simp_all [SizeForm.headerLen, SizeForm.extraBytes]
  | u64 =>
    simp only [SizeForm.fits, decide_eq_true_eq] at h
    unfold SizeForm.canonical at hlen ⊢
    split_ifs at hlen ⊢ <;> simp_all [SizeForm.headerLen, SizeForm.extraBytes]

theorem encodeBE_length (w n : Nat) : (encodeBE w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [encodeBE, ih]

theorem decodeBE_append_singleton (bs : List UInt8) (b : UInt8) :
    decodeBE (bs ++ [b]) = decodeBE bs * 256 + b.toNat := by
  simp [decodeBE, List.foldl_append]

theorem decodeBE_encodeBE (w n : Nat) (h : n < 256 ^ w) :
    decodeBE (encodeBE w n) = n := by
  induction w generalizing n with
  | zero =>
    simp at h
    subst h
    rfl
  | succ w ih =>
    rw [encodeBE, decodeBE_append_singleton]
    have hdiv : n / 256 < 256 ^ w := by
      rw [Nat.pow_succ] at h
      exact Nat.div_lt_of_lt_mul (by omega)
    rw [ih (n / 256) hdiv, u8_toNat_ofNat]
    have : n % 256 % 256 = n % 256 := Nat.mod_eq_of_lt (Nat.mod_lt n (by decide))
    omega

theorem header_encodeList_length (h : Header) :
    h.encodeList.length = h.headerLen := by
  simp [Header.encodeList, Header.headerLen, SizeForm.headerLen, encodeBE_length]
  omega

private theorem firstByte_div_mod (hi code : Nat) (hhi : hi < 16) (hcode : code < 13) :
    (UInt8.ofNat (hi * 16 + code)).toNat / 16 = hi ∧
    (UInt8.ofNat (hi * 16 + code)).toNat % 16 = code := by
  rw [u8_toNat_ofNat]
  have hlt : hi * 16 + code < 256 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  constructor <;> omega

private theorem encodeBE_1 (n : Nat) : encodeBE 1 n = [UInt8.ofNat (n % 256)] := rfl

private theorem encodeBE_2 (n : Nat) :
    encodeBE 2 n = [UInt8.ofNat (n / 256 % 256), UInt8.ofNat (n % 256)] := rfl

private theorem encodeBE_4 (n : Nat) :
    encodeBE 4 n = [
      UInt8.ofNat (n / 256 / 256 / 256 % 256),
      UInt8.ofNat (n / 256 / 256 % 256),
      UInt8.ofNat (n / 256 % 256),
      UInt8.ofNat (n % 256)
    ] := rfl

private theorem encodeBE_8 (n : Nat) :
    encodeBE 8 n = [
      UInt8.ofNat (n / 256 / 256 / 256 / 256 / 256 / 256 / 256 % 256),
      UInt8.ofNat (n / 256 / 256 / 256 / 256 / 256 / 256 % 256),
      UInt8.ofNat (n / 256 / 256 / 256 / 256 / 256 % 256),
      UInt8.ofNat (n / 256 / 256 / 256 / 256 % 256),
      UInt8.ofNat (n / 256 / 256 / 256 % 256),
      UInt8.ofNat (n / 256 / 256 % 256),
      UInt8.ofNat (n / 256 % 256),
      UInt8.ofNat (n % 256)
    ] := rfl

theorem header_decodePrefix_encodeList {h : Header} (hfit : h.fitsSqlite3541 = true)
    (off : Nat) (rest : List UInt8) :
    Header.decodePrefix off (h.encodeList ++ rest) = .ok (h, rest) := by
  rcases h with ⟨tag, form, sz⟩
  have hcode := tag_code_lt tag
  cases form with
  | inline n =>
    simp only [Header.fitsSqlite3541, SizeForm.fitsSqlite3541, decide_eq_true_eq] at hfit
    rcases hfit with ⟨hn, rfl⟩
    obtain ⟨hdiv, hmod⟩ := firstByte_div_mod sz tag.code (by omega) hcode
    simp only [Header.encodeList, SizeForm.highNibble, SizeForm.extraBytes, encodeBE,
               List.cons_append, List.nil_append, Header.decodePrefix, hdiv, hmod,
               tag_ofCode_code, hn, ↓reduceIte]
  | u8 =>
    simp only [Header.fitsSqlite3541, SizeForm.fitsSqlite3541, decide_eq_true_eq] at hfit
    obtain ⟨hdiv, hmod⟩ := firstByte_div_mod 12 tag.code (by decide) hcode
    have hb0 : (UInt8.ofNat (sz % 256)).toNat = sz := by
      rw [u8_toNat_ofNat]
      have : sz % 256 = sz := Nat.mod_eq_of_lt hfit
      rw [this, Nat.mod_eq_of_lt hfit]
    simp only [Header.encodeList, SizeForm.highNibble, SizeForm.extraBytes, encodeBE_1,
               List.cons_append, List.nil_append, Header.decodePrefix, hdiv, hmod,
               tag_ofCode_code, hb0]
    rfl
  | u16 =>
    simp only [Header.fitsSqlite3541, SizeForm.fitsSqlite3541, decide_eq_true_eq] at hfit
    obtain ⟨hdiv, hmod⟩ := firstByte_div_mod 13 tag.code (by decide) hcode
    have hdec := decodeBE_encodeBE 2 sz (by omega)
    rw [encodeBE_2] at hdec
    simp only [Header.encodeList, SizeForm.highNibble, SizeForm.extraBytes, encodeBE_2,
               List.cons_append, List.nil_append, Header.decodePrefix, hdiv, hmod,
               tag_ofCode_code, hdec]
    rfl
  | u32 =>
    simp only [Header.fitsSqlite3541, SizeForm.fitsSqlite3541, decide_eq_true_eq] at hfit
    obtain ⟨hdiv, hmod⟩ := firstByte_div_mod 14 tag.code (by decide) hcode
    have hdec := decodeBE_encodeBE 4 sz (by omega)
    rw [encodeBE_4] at hdec
    simp only [Header.encodeList, SizeForm.highNibble, SizeForm.extraBytes, encodeBE_4,
               List.cons_append, List.nil_append, Header.decodePrefix, hdiv, hmod,
               tag_ofCode_code, hdec]
    rfl
  | u64 =>
    simp only [Header.fitsSqlite3541, SizeForm.fitsSqlite3541, decide_eq_true_eq] at hfit
    obtain ⟨hdiv, hmod⟩ := firstByte_div_mod 15 tag.code (by decide) hcode
    have hz4 : sz / 256 / 256 / 256 / 256 = 0 := by omega
    have hdec := decodeBE_encodeBE 4 sz (by omega)
    rw [encodeBE_4] at hdec
    simp only [Header.encodeList, SizeForm.highNibble, SizeForm.extraBytes, encodeBE_8,
               List.cons_append, List.nil_append, Header.decodePrefix, hdiv, hmod,
               tag_ofCode_code, hz4, Nat.zero_div, Nat.zero_mod, hdec]
    rfl

theorem header_decodePrefix_canonical (tag : Tag) {size : Nat} (h : size < 2 ^ 32)
    (off : Nat) (rest : List UInt8) :
    Header.decodePrefix off ((Header.canonical tag size).encodeList ++ rest) =
      .ok (Header.canonical tag size, rest) :=
  header_decodePrefix_encodeList (h := Header.canonical tag size)
    (sizeForm_canonical_fitsSqlite3541 h) off rest

private theorem firstByte_reconstruct (b : UInt8) (t : Tag) (hcode : t.code = b.toNat % 16) :
    UInt8.ofNat (b.toNat / 16 * 16 + t.code) = b := by
  apply u8_eq_of_toNat
  rw [u8_toNat_ofNat, hcode]
  have hlt : b.toNat < 256 := b.toNat_lt
  have : b.toNat / 16 * 16 + b.toNat % 16 = b.toNat := by omega
  rw [this, Nat.mod_eq_of_lt hlt]

theorem header_encodeList_decodePrefix {off : Nat} {bs rest : List UInt8} {h : Header}
    (hd : Header.decodePrefix off bs = .ok (h, rest)) :
    bs = h.encodeList ++ rest := by
  match bs with
  | [] => simp [Header.decodePrefix] at hd
  | first :: tail =>
    simp only [Header.decodePrefix] at hd
    cases htag : Tag.ofCode? (first.toNat % 16) with
    | none => simp [htag] at hd
    | some tag =>
      have hcode := tag_code_of_ofCode htag
      have hfirst := firstByte_reconstruct first tag hcode
      simp only [htag] at hd
      by_cases h11 : first.toNat / 16 ≤ 11
      · simp only [h11, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hd
        rcases hd with ⟨rfl, rfl⟩
        simp [Header.encodeList, SizeForm.highNibble, SizeForm.extraBytes, encodeBE, hfirst]
      · simp only [h11, ↓reduceIte] at hd
        by_cases h12 : first.toNat / 16 = 12
        · simp only [h12, ↓reduceIte] at hd
          match tail with
          | [] => simp at hd
          | b0 :: tail' =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at hd
            rcases hd with ⟨rfl, rfl⟩
            have hb0 : UInt8.ofNat (b0.toNat % 256) = b0 := by
              apply u8_eq_of_toNat
              rw [u8_toNat_ofNat, Nat.mod_eq_of_lt b0.toNat_lt, Nat.mod_eq_of_lt b0.toNat_lt]
            simp only [Header.encodeList, SizeForm.highNibble, SizeForm.extraBytes, encodeBE_1,
                       List.cons_append, List.nil_append, ← h12, hfirst, hb0]
        · simp only [h12, ↓reduceIte] at hd
          by_cases h13 : first.toNat / 16 = 13
          · simp only [h13, ↓reduceIte] at hd
            match tail with
            | [] | [_] => simp at hd
            | b0 :: b1 :: tail' =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at hd
              rcases hd with ⟨rfl, rfl⟩
              have h0 := b0.toNat_lt
              have h1 := b1.toNat_lt
              have hb0 : UInt8.ofNat (decodeBE [b0, b1] / 256 % 256) = b0 := by
                apply u8_eq_of_toNat
                rw [u8_toNat_ofNat]
                simp only [decodeBE, List.foldl, Nat.zero_mul, Nat.zero_add]
                omega
              have hb1 : UInt8.ofNat (decodeBE [b0, b1] % 256) = b1 := by
                apply u8_eq_of_toNat
                rw [u8_toNat_ofNat]
                simp only [decodeBE, List.foldl, Nat.zero_mul, Nat.zero_add]
                omega
              simp only [Header.encodeList, SizeForm.highNibble, SizeForm.extraBytes, encodeBE_2,
                         List.cons_append, List.nil_append, ← h13, hfirst, hb0, hb1]
          · simp only [h13, ↓reduceIte] at hd
            by_cases h14 : first.toNat / 16 = 14
            · simp only [h14, ↓reduceIte] at hd
              match tail with
              | [] | [_] | [_, _] | [_, _, _] => simp at hd
              | b0 :: b1 :: b2 :: b3 :: tail' =>
                simp only [Except.ok.injEq, Prod.mk.injEq] at hd
                rcases hd with ⟨rfl, rfl⟩
                have h0 := b0.toNat_lt
                have h1 := b1.toNat_lt
                have h2 := b2.toNat_lt
                have h3 := b3.toNat_lt
                have hb0 : UInt8.ofNat (decodeBE [b0, b1, b2, b3] / 256 / 256 / 256 % 256) = b0 := by
                  apply u8_eq_of_toNat
                  rw [u8_toNat_ofNat]
                  simp only [decodeBE, List.foldl, Nat.zero_mul, Nat.zero_add]
                  omega
                have hb1 : UInt8.ofNat (decodeBE [b0, b1, b2, b3] / 256 / 256 % 256) = b1 := by
                  apply u8_eq_of_toNat
                  rw [u8_toNat_ofNat]
                  simp only [decodeBE, List.foldl, Nat.zero_mul, Nat.zero_add]
                  omega
                have hb2 : UInt8.ofNat (decodeBE [b0, b1, b2, b3] / 256 % 256) = b2 := by
                  apply u8_eq_of_toNat
                  rw [u8_toNat_ofNat]
                  simp only [decodeBE, List.foldl, Nat.zero_mul, Nat.zero_add]
                  omega
                have hb3 : UInt8.ofNat (decodeBE [b0, b1, b2, b3] % 256) = b3 := by
                  apply u8_eq_of_toNat
                  rw [u8_toNat_ofNat]
                  simp only [decodeBE, List.foldl, Nat.zero_mul, Nat.zero_add]
                  omega
                simp only [Header.encodeList, SizeForm.highNibble, SizeForm.extraBytes, encodeBE_4,
                           List.cons_append, List.nil_append, ← h14, hfirst, hb0, hb1, hb2, hb3]
            · simp only [h14, ↓reduceIte] at hd
              have h15 : first.toNat / 16 = 15 := by
                have := first.toNat_lt; omega
              match tail with
              | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tail' =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hd
                split at hd
                · rename_i hz
                  rcases hz with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
                  simp only [Except.ok.injEq, Prod.mk.injEq] at hd
                  rcases hd with ⟨rfl, rfl⟩
                  have h4 := b4.toNat_lt
                  have h5 := b5.toNat_lt
                  have h6 := b6.toNat_lt
                  have h7 := b7.toNat_lt
                  have hlt : decodeBE [b4, b5, b6, b7] < 2 ^ 32 := by
                    simp only [decodeBE, List.foldl, Nat.zero_mul, Nat.zero_add]
                    omega
                  have hz4 : decodeBE [b4, b5, b6, b7] / 256 / 256 / 256 / 256 = 0 := by omega
                  have hb4 : UInt8.ofNat (decodeBE [b4, b5, b6, b7] / 256 / 256 / 256 % 256) = b4 := by
                    apply u8_eq_of_toNat
                    rw [u8_toNat_ofNat]
                    simp only [decodeBE, List.foldl, Nat.zero_mul, Nat.zero_add]
                    omega
                  have hb5 : UInt8.ofNat (decodeBE [b4, b5, b6, b7] / 256 / 256 % 256) = b5 := by
                    apply u8_eq_of_toNat
                    rw [u8_toNat_ofNat]
                    simp only [decodeBE, List.foldl, Nat.zero_mul, Nat.zero_add]
                    omega
                  have hb6 : UInt8.ofNat (decodeBE [b4, b5, b6, b7] / 256 % 256) = b6 := by
                    apply u8_eq_of_toNat
                    rw [u8_toNat_ofNat]
                    simp only [decodeBE, List.foldl, Nat.zero_mul, Nat.zero_add]
                    omega
                  have hb7 : UInt8.ofNat (decodeBE [b4, b5, b6, b7] % 256) = b7 := by
                    apply u8_eq_of_toNat
                    rw [u8_toNat_ofNat]
                    simp only [decodeBE, List.foldl, Nat.zero_mul, Nat.zero_add]
                    omega
                  simp only [Header.encodeList, SizeForm.highNibble, SizeForm.extraBytes, encodeBE_8,
                             List.cons_append, List.nil_append, ← h15, hfirst, hz4,
                             Nat.zero_div, Nat.zero_mod, hb4, hb5, hb6, hb7]
                  rfl
                · simp at hd
              | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _]
              | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
                simp at hd

theorem header_decodePrefix_reservedTag (off : Nat) (b : UInt8) (rest : List UInt8)
    (h : 13 ≤ b.toNat % 16) :
    Header.decodePrefix off (b :: rest) = .error (.reservedTag (b.toNat % 16) off) := by
  simp [Header.decodePrefix, tag_ofCode_reserved h]

theorem header_decodePrefix_fitsSqlite3541 {off : Nat} {bs rest : List UInt8} {h : Header}
    (hd : Header.decodePrefix off bs = .ok (h, rest)) :
    h.fitsSqlite3541 = true := by
  match bs with
  | [] => simp [Header.decodePrefix] at hd
  | first :: tail =>
    simp only [Header.decodePrefix] at hd
    cases htag : Tag.ofCode? (first.toNat % 16) with
    | none => simp [htag] at hd
    | some tag =>
      simp only [htag] at hd
      by_cases h11 : first.toNat / 16 ≤ 11
      · simp only [h11, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hd
        rcases hd with ⟨rfl, rfl⟩
        simp [Header.fitsSqlite3541, SizeForm.fitsSqlite3541, h11]
      · simp only [h11, ↓reduceIte] at hd
        by_cases h12 : first.toNat / 16 = 12
        · simp only [h12, ↓reduceIte] at hd
          match tail with
          | [] => simp at hd
          | b0 :: _ =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at hd
            rcases hd with ⟨rfl, rfl⟩
            simp [Header.fitsSqlite3541, SizeForm.fitsSqlite3541, b0.toNat_lt]
        · simp only [h12, ↓reduceIte] at hd
          by_cases h13 : first.toNat / 16 = 13
          · simp only [h13, ↓reduceIte] at hd
            match tail with
            | [] | [_] => simp at hd
            | b0 :: b1 :: _ =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at hd
              rcases hd with ⟨rfl, rfl⟩
              have h0 := b0.toNat_lt; have h1 := b1.toNat_lt
              simp only [Header.fitsSqlite3541, SizeForm.fitsSqlite3541, decodeBE, List.foldl,
                         Nat.zero_mul, Nat.zero_add, decide_eq_true_eq]
              omega
          · simp only [h13, ↓reduceIte] at hd
            by_cases h14 : first.toNat / 16 = 14
            · simp only [h14, ↓reduceIte] at hd
              match tail with
              | [] | [_] | [_, _] | [_, _, _] => simp at hd
              | b0 :: b1 :: b2 :: b3 :: _ =>
                simp only [Except.ok.injEq, Prod.mk.injEq] at hd
                rcases hd with ⟨rfl, rfl⟩
                have h0 := b0.toNat_lt; have h1 := b1.toNat_lt
                have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
                simp only [Header.fitsSqlite3541, SizeForm.fitsSqlite3541, decodeBE, List.foldl,
                           Nat.zero_mul, Nat.zero_add, decide_eq_true_eq]
                omega
            · simp only [h14, ↓reduceIte] at hd
              match tail with
              | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _ =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hd
                split at hd
                · simp only [Except.ok.injEq, Prod.mk.injEq] at hd
                  rcases hd with ⟨rfl, rfl⟩
                  have h4 := b4.toNat_lt; have h5 := b5.toNat_lt
                  have h6 := b6.toNat_lt; have h7 := b7.toNat_lt
                  simp only [Header.fitsSqlite3541, SizeForm.fitsSqlite3541, decodeBE, List.foldl,
                             Nat.zero_mul, Nat.zero_add, decide_eq_true_eq]
                  omega
                · simp at hd
              | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _]
              | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
                simp at hd

end Silmaril.Proofs.Formats.Sqlite.Jsonb.Header
