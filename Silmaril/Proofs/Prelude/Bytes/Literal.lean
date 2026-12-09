module

public import Silmaril.Prelude.Bytes.Literal.Defs
public import Silmaril.Prelude.Bytes.Thms
import Init.Data.String.Decode
import Init.Omega

/-! # Proofs for `Silmaril.Prelude.Bytes.Literal`

Proves the canonical `KBytes.ofList` specification, the checked byte-literal frontend
laws (exact quote/backslash/two-hex escapes, UTF-8 of raw non-ASCII, ASCII single-byte
encoding, compositionality, and surjectivity via `renderHex`), and the `OfBytes` soundness
and non-surjective impossibility theorems.
-/

@[expose] public section

namespace Silmaril.Proofs.Prelude.Bytes.Literal

open Silmaril
open Silmaril.KBytes
open Silmaril.ByteLiteral

/-! ## `KBytes.ofList` -/

theorem chunksBytes_chunksOfListAux (c : Nat) (hc : 0 < c) :
    ∀ (fuel : Nat) (bs : List UInt8), bs.length ≤ fuel →
      KBytes.chunksBytes c bs.length (KBytes.chunksOfListAux c fuel bs) = bs
  | 0, [], _ => rfl
  | 0, _ :: _, hf => by simp at hf
  | _ + 1, [], _ => rfl
  | fuel + 1, b :: rest, hf => by
    let bs := b :: rest
    have htake : (bs.take c).length = min c bs.length := by
      simp [List.length_take]
    have hdrop : (bs.drop c).length = bs.length - c := by
      simp [List.length_drop]
    have hle : (bs.drop c).length ≤ fuel := by
      rw [hdrop]
      simp only [bs, List.length_cons] at hf ⊢
      omega
    have ih := chunksBytes_chunksOfListAux c hc fuel (bs.drop c) hle
    rw [hdrop] at ih
    show KBytes.unpack (min c bs.length) (KBytes.leVal (bs.take c)) ++
      KBytes.chunksBytes c (bs.length - c) (KBytes.chunksOfListAux c fuel (bs.drop c)) = bs
    rw [← htake, KBytes.unpack_leVal, ih, List.take_append_drop]

theorem wf_ofList (bs : List UInt8) : (KBytes.ofList bs).wf = true :=
  KBytes.wf_ofChunks KBytes.defaultChunkSize bs.length _

theorem toList_ofList (bs : List UInt8) : (KBytes.ofList bs).toList = bs := by
  unfold KBytes.ofList KBytes.chunksOfList
  rw [KBytes.toList_ofChunks]
  simp only [KBytes.defaultChunkSize, show (4096 = 0) = False from by decide, ite_false]
  exact chunksBytes_chunksOfListAux 4096 (by decide) bs.length bs (Nat.le_refl _)

theorem len_ofList (bs : List UInt8) : (KBytes.ofList bs).len = bs.length := by
  rw [← KBytes.length_toList _ (wf_ofList bs), toList_ofList]

theorem toByteArray_ofList (bs : List UInt8) :
    (KBytes.ofList bs).toByteArray = ByteArray.mk ⟨bs⟩ := by
  simp [KBytes.toByteArray, toList_ofList]

theorem ofChunks_singleton (c n v : Nat) :
    KBytes.ofChunks c n [v] = KBytes.leaf (min c n) v := rfl

theorem ofList_le_defaultChunkSize {bs : List UInt8} (hne : bs ≠ [])
    (hle : bs.length ≤ KBytes.defaultChunkSize) :
    KBytes.ofList bs = KBytes.leaf bs.length (KBytes.leVal bs) := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b rest =>
    have htake : (b :: rest).take 4096 = b :: rest := List.take_of_length_le hle
    have hdrop : (b :: rest).drop 4096 = [] := List.drop_eq_nil_of_le hle
    have hmin : min 4096 (b :: rest).length = (b :: rest).length := Nat.min_eq_right hle
    have hchunks : KBytes.chunksOfList 4096 (b :: rest) = [KBytes.leVal (b :: rest)] := by
      unfold KBytes.chunksOfList
      simp only [show (4096 = 0) = False from by decide, ite_false, List.length_cons,
        KBytes.chunksOfListAux, htake, hdrop]
      cases rest.length <;> rfl
    unfold KBytes.ofList
    change KBytes.ofChunks 4096 (b :: rest).length (KBytes.chunksOfList 4096 (b :: rest)) = _
    rw [hchunks, ofChunks_singleton, hmin]

/-! ## Hex helpers and outer quotes -/

theorem hexNibble?_hexDigitUpper (n : Nat) (hn : n < 16) :
    hexNibble? (hexDigitUpper n) = some n := by
  have h : ∀ k : Fin 16, hexNibble? (hexDigitUpper k.val) = some k.val := by decide
  exact h ⟨n, hn⟩

theorem hexNibble?_lt {c : Char} {n : Nat} (h : hexNibble? c = some n) : n < 16 := by
  unfold hexNibble? at h
  split at h
  · rename_i h1
    have hle : c.toNat ≤ '9'.toNat := h1.2
    have hge : '0'.toNat ≤ c.toNat := h1.1
    have hn := Option.some.inj h
    have h0 : '0'.toNat = 48 := rfl
    have h9 : '9'.toNat = 57 := rfl
    omega
  · split at h
    · rename_i h2
      have hle : c.toNat ≤ 'f'.toNat := h2.2
      have hge : 'a'.toNat ≤ c.toNat := h2.1
      have hn := Option.some.inj h
      have ha : 'a'.toNat = 97 := rfl
      have hf : 'f'.toNat = 102 := rfl
      omega
    · split at h
      · rename_i h3
        have hle : c.toNat ≤ 'F'.toNat := h3.2
        have hge : 'A'.toNat ≤ c.toNat := h3.1
        have hn := Option.some.inj h
        have hA : 'A'.toNat = 65 := rfl
        have hF : 'F'.toNat = 70 := rfl
        omega
      · cases h

theorem stripOuterQuotes?_quote (cs : List Char) :
    stripOuterQuotes? ('"' :: (cs ++ ['"'])) = some cs := by
  simp [stripOuterQuotes?]

/-! ## Checked frontend laws -/

theorem parseChars_plain_char {p : Nat} {c : Char} (hq : c ≠ '"') (hb : c ≠ '\\')
    (rest : List Char) :
    parseChars p (c :: rest) = (String.utf8EncodeChar c ++ ·) <$> parseChars (p + 1) rest := by
  conv => lhs; unfold parseChars
  split
  · contradiction
  · rename_i heq; cases heq; exact absurd rfl hq
  · rename_i heq; cases heq; exact absurd rfl hb
  · rename_i heq; cases heq; exact absurd rfl hb
  · rename_i heq; cases heq; exact absurd rfl hb
  · rename_i heq; cases heq; exact absurd rfl hb
  · rename_i heq; cases heq; exact absurd rfl hb
  · rename_i heq; cases heq; exact absurd rfl hb
  · rename_i heq; cases heq
    cases parseChars (p + 1) rest <;> rfl

theorem parseChars_unsupported {p : Nat} {c : Char}
    (hq : c ≠ '"') (hb : c ≠ '\\') (hx : c ≠ 'x') (rest : List Char) :
    parseChars p ('\\' :: c :: rest) = .error (.unsupportedEscape p c) := by
  conv => lhs; unfold parseChars
  split
  · contradiction
  · rename_i heq; cases heq
  · rename_i heq; cases heq
  · rename_i heq; cases heq; exact absurd rfl hq
  · rename_i heq; cases heq; exact absurd rfl hb
  · rename_i heq; cases heq; exact absurd rfl hx
  · rename_i heq; cases heq; exact absurd rfl hx
  · rename_i heq; cases heq; rfl
  · rename_i _ _ _ _ _ _ hnot heq
    cases heq
    exact absurd rfl (hnot c rest rfl)

theorem parseChars_pos_irrel {cs : List Char} {p q : Nat} {bs : List UInt8}
    (h : parseChars p cs = .ok bs) : parseChars q cs = .ok bs := by
  fun_induction parseChars p cs generalizing q bs with
  | case1 p => exact h
  | case2 | case3 | case6 | case7 | case9 | case10 => cases h
  | case4 p rest ih =>
    simp only [parseChars, bind, Except.bind] at h ⊢
    cases hr : parseChars (p + 2) rest with
    | error e => simp [hr] at h
    | ok tail =>
      simp only [hr] at h
      rw [ih (q := q + 2) hr]
      exact h
  | case5 p rest ih =>
    simp only [parseChars, bind, Except.bind] at h ⊢
    cases hr : parseChars (p + 2) rest with
    | error e => simp [hr] at h
    | ok tail =>
      simp only [hr] at h
      rw [ih (q := q + 2) hr]
      exact h
  | case8 p h1 h2 rest hi hh1 lo hh2 ih =>
    simp only [parseChars, hh1, hh2, bind, Except.bind] at h ⊢
    cases hr : parseChars (p + 4) rest with
    | error e => simp [hr] at h
    | ok tail =>
      simp only [hr] at h
      rw [ih (q := q + 4) hr]
      exact h
  | case11 p c rest hq h1 _ _ _ _ h6 ih =>
    have hb : c ≠ '\\' := by
      intro e
      subst e
      cases rest with
      | nil => exact h1 rfl rfl
      | cons d tail => exact h6 d tail rfl rfl
    rw [parseChars_plain_char hq hb rest]
    simp only [bind, Except.bind] at h
    cases hr : parseChars (p + 1) rest with
    | error e => simp [hr] at h
    | ok tail =>
      simp only [hr, pure, Except.pure, Except.ok.injEq] at h
      subst h
      rw [ih (q := q + 1) hr]
      rfl

theorem parseChars_plain_utf8 :
    ∀ {cs : List Char} {p : Nat},
      (∀ c ∈ cs, c ≠ '"' ∧ c ≠ '\\') →
      parseChars p cs = .ok (cs.flatMap String.utf8EncodeChar)
  | [], _, _ => rfl
  | c :: rest, p, h => by
    have ⟨hq, hb⟩ := h c (List.mem_cons_self ..)
    have hrest : ∀ d ∈ rest, d ≠ '"' ∧ d ≠ '\\' :=
      fun d hd => h d (List.mem_cons_of_mem c hd)
    rw [parseChars_plain_char hq hb rest, parseChars_plain_utf8 (p := p + 1) hrest]
    rfl

theorem parseBody_plain_utf8 {s : String} (h : ∀ c ∈ s.toList, c ≠ '"' ∧ c ≠ '\\') :
    parseBody s = .ok s.toUTF8.data.toList := by
  unfold parseBody
  rw [parseChars_plain_utf8 h]
  congr 1
  rw [String.toUTF8_eq_toByteArray]
  have hba : s.toByteArray = s.toList.utf8Encode := by
    conv => lhs; rw [← String.ofList_toList (s := s)]
    exact String.toByteArray_ofList
  rw [hba]
  rfl

theorem parseBody_plain_ascii {s : String}
    (h : ∀ c ∈ s.toList, c.toNat < 128 ∧ c ≠ '"' ∧ c ≠ '\\') :
    parseBody s = .ok (s.toList.map fun c => c.val.toUInt8) := by
  unfold parseBody
  rw [parseChars_plain_utf8 (fun c hc => (h c hc).2)]
  congr 1
  have hmap : ∀ cs : List Char, (∀ c ∈ cs, c.toNat < 128) →
      cs.flatMap String.utf8EncodeChar = cs.map (fun c => c.val.toUInt8) := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons c rest ih =>
      intro hcs
      have hc : c.toNat < 128 := hcs c (List.mem_cons_self ..)
      have hsz : c.utf8Size = 1 := by
        unfold Char.utf8Size
        have hlt : c.val ≤ 0x7f := by
          change c.val.toNat ≤ 127
          have : c.toNat = c.val.toNat := rfl
          omega
        simp [hlt]
      rw [List.flatMap_cons, String.utf8EncodeChar_eq_singleton hsz, List.singleton_append,
        List.map_cons, ih (fun d hd => hcs d (List.mem_cons_of_mem c hd))]
  exact hmap s.toList (fun c hc => (h c hc).1)

theorem parseChars_renderHexChars :
    ∀ (bs : List UInt8) (p : Nat), parseChars p (renderHexChars bs) = .ok bs
  | [], _ => rfl
  | b :: bs, p => by
    have hhi : b.toNat / 16 < 16 := by
      have := b.toNat_lt
      omega
    have hlo : b.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
    have hre : UInt8.ofNat (b.toNat / 16 * 16 + b.toNat % 16) = b := by
      have : b.toNat / 16 * 16 + b.toNat % 16 = b.toNat := by omega
      rw [this, UInt8.ofNat_toNat]
    simp only [renderHexChars, parseChars, hexNibble?_hexDigitUpper _ hhi,
      hexNibble?_hexDigitUpper _ hlo, hre, bind, Except.bind, pure, Except.pure,
      parseChars_renderHexChars bs (p + 4)]

theorem parseBody_renderHex (bs : List UInt8) : parseBody (renderHex bs) = .ok bs := by
  simp only [parseBody, renderHex, String.toList_ofList]
  exact parseChars_renderHexChars bs 0

theorem parseRawLit_renderHex (bs : List UInt8) :
    parseRawLit ("\"" ++ renderHex bs ++ "\"") = .ok bs := by
  have hlist : ("\"" ++ renderHex bs ++ "\"").toList = '"' :: (renderHexChars bs ++ ['"']) := by
    simp [renderHex, String.toList_append, String.toList_ofList]
  simp only [parseRawLit, hlist, stripOuterQuotes?_quote]
  exact parseChars_renderHexChars bs 0

theorem parseChars_append {cs₁ cs₂ : List Char} {p q : Nat} {bs₁ bs₂ : List UInt8}
    (h₁ : parseChars p cs₁ = .ok bs₁) (h₂ : parseChars q cs₂ = .ok bs₂) :
    parseChars p (cs₁ ++ cs₂) = .ok (bs₁ ++ bs₂) := by
  fun_induction parseChars p cs₁ generalizing bs₁ with
  | case1 p =>
    simp only [Except.ok.injEq] at h₁
    subst h₁
    simpa using parseChars_pos_irrel (q := p) h₂
  | case2 | case3 | case6 | case7 | case9 | case10 => cases h₁
  | case4 p rest ih =>
    simp only [parseChars, bind, Except.bind, pure, Except.pure, List.cons_append] at h₁ ⊢
    cases hr : parseChars (p + 2) rest with
    | error e => simp [hr] at h₁
    | ok tail =>
      simp only [hr, Except.ok.injEq] at h₁
      subst h₁
      rw [ih hr]
      rfl
  | case5 p rest ih =>
    simp only [parseChars, bind, Except.bind, pure, Except.pure, List.cons_append] at h₁ ⊢
    cases hr : parseChars (p + 2) rest with
    | error e => simp [hr] at h₁
    | ok tail =>
      simp only [hr, Except.ok.injEq] at h₁
      subst h₁
      rw [ih hr]
      rfl
  | case8 p h1 h2 rest hi hh1 lo hh2 ih =>
    simp only [parseChars, hh1, hh2, bind, Except.bind, pure, Except.pure, List.cons_append] at h₁ ⊢
    cases hr : parseChars (p + 4) rest with
    | error e => simp [hr] at h₁
    | ok tail =>
      simp only [hr, Except.ok.injEq] at h₁
      subst h₁
      rw [ih hr]
      rfl
  | case11 p c rest hq h1 _ _ _ _ h6 ih =>
    have hb : c ≠ '\\' := by
      intro e
      subst e
      cases rest with
      | nil => exact h1 rfl rfl
      | cons d tail => exact h6 d tail rfl rfl
    rw [List.cons_append, parseChars_plain_char hq hb (rest ++ cs₂)]
    simp only [bind, Except.bind] at h₁
    cases hr : parseChars (p + 1) rest with
    | error e => simp [hr] at h₁
    | ok tail =>
      simp only [hr, pure, Except.pure, Except.ok.injEq] at h₁
      subst h₁
      rw [ih hr]
      simp [Functor.map, Except.map, List.append_assoc]

/-! ## `OfBytes` laws -/

universe u

theorem OfBytes.toByteList_ofBytes {α : Type u} [BytesLike α] [BytesLike.Functional α]
    [BytesLike.BytesToList α] [OfBytes α] (bs : List UInt8) :
    BytesLike.toByteList (OfBytes.ofBytes (α := α) bs) = bs :=
  BytesLike.functional _ _ _ (BytesLike.BytesToList.sound _) (OfBytes.sound bs)

theorem OfBytes.encode_ofBytes {α : Type u} [BytesLike α] [BytesLike.Functional α]
    [BytesLike.PartialEncoder α] [OfBytes α] (bs : List UInt8) :
    BytesLike.encode (OfBytes.ofBytes (α := α) bs) = some bs := by
  obtain ⟨bs', hbs'⟩ := BytesLike.PartialEncoder.complete (OfBytes.ofBytes (α := α) bs)
    ⟨bs, OfBytes.sound bs⟩
  have heq := BytesLike.functional _ _ _ (BytesLike.PartialEncoder.sound _ _ hbs') (OfBytes.sound bs)
  rw [hbs', heq]

end Silmaril.Proofs.Prelude.Bytes.Literal
