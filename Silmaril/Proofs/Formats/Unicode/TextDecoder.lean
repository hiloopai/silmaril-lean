module

public import Silmaril.Formats.Unicode.TextDecoder.Defs
public import Silmaril.Formats.TextDecoder.Partial.Defs
import Silmaril.Formats.Unicode.CodePoint.Thms
import Silmaril.Formats.Unicode.UTF8.Thms
import Silmaril.Formats.Unicode.UTF16.Thms
import Silmaril.Formats.Unicode.WTF8.Thms
import Silmaril.Formats.Unicode.UTF32.Thms
import Silmaril.Formats.Unicode.Punycode.Thms
import Silmaril.Formats.Utf16.Thms
public import Silmaril.Formats.TextDecoder.Instances.Thms
public import Silmaril.Formats.TextDecoder.Pipeline.Thms

/-! Proofs for `Silmaril.Formats.Unicode.TextDecoder.Thms`. -/

public section

namespace Silmaril.Proofs.Formats.Unicode.TextDecoder

open Silmaril.Formats.TextDecoder
open CategoryTheory
open Silmaril.Formats.Unicode
open Silmaril.Formats.Unicode.Decoders
open Silmaril.Formats.Utf16 (Endian)

theorem utf8Dec_eq_utf8StrictDec : utf8Dec = utf8StrictDec := by
  funext b
  simp only [utf8Dec, utf8StrictDec, Silmaril.Unicode.utf8?, UTF8.decodeStrict_eq_fromUTF8?,
    Option.map_map]
  cases String.fromUTF8? b.toByteArray <;> simp

theorem utf8Dec_eq_some_iff {b : List UInt8} {s : String} :
    utf8Dec b = some s ↔ b = UTF8.encodeChars s.toList := by
  rw [utf8Dec_eq_utf8StrictDec, utf8StrictDec, ← UTF8.decodeStrict_eq_some_iff]
  constructor
  · intro h
    cases hd : UTF8.decodeStrict b with
    | none => simp [hd] at h
    | some cs => simp only [hd, Option.map_some, Option.some.injEq] at h; subst h
                 simp [String.toList_ofList]
  · intro h; simp [h, String.ofList_toList]

theorem exactlyOne_eq_some_iff {σ α : Type} {step : List σ → Option (α × List σ)}
    {enc : α → List σ} (h : ∀ b r a, step b = some (a, r) ↔ b = enc a ++ r)
    {b : List σ} {a : α} : exactlyOne step b = some a ↔ b = enc a := by
  unfold exactlyOne
  constructor
  · intro h'
    split at h'
    · next a' hs => cases h'; simpa using (h _ _ _).mp hs
    · cases h'
  · intro hb
    rw [(h b [] a).mpr (by simp [hb])]

theorem utf8Codeword_eq_some_iff {b : List UInt8} {c : Char} :
    Decoders.utf8Codeword b = some c ↔ b = UTF8.encodeChar c :=
  exactlyOne_eq_some_iff (fun _ _ _ => UTF8.decodeOneStrict_eq_some_iff)

theorem utf8Codeword_eq : Silmaril.Formats.TextDecoder.utf8Codeword = Decoders.utf8Codeword := by
  funext b
  apply Option.ext
  intro c
  rw [utf8Codeword_eq_some_iff]
  unfold Silmaril.Formats.TextDecoder.utf8Codeword
  constructor
  · intro h
    split at h
    · next s hs =>
      split at h
      · next c' hc =>
        cases h
        have := utf8Dec_eq_some_iff.mp hs
        rw [hc] at this; simpa [UTF8.encodeChars] using this
      · cases h
    · cases h
  · intro h
    have hs : utf8Dec b = some (String.ofList [c]) :=
      utf8Dec_eq_some_iff.mpr (by simp [UTF8.encodeChars, h])
    simp only [utf8Dec] at hs
    rw [hs]; simp

theorem utf16Codeword_eq_some_iff {us : List UInt16} {c : Char} :
    Decoders.utf16Codeword us = some c ↔ us = UTF16.encodeChar c :=
  exactlyOne_eq_some_iff (fun _ _ _ => UTF16.decodeOne_eq_some_iff)

/-- The bytes of one character agree between `Silmaril.Unicode.utf16` and `UTF16`. -/
theorem utf16Units_bytes (be : Bool) (c : Char) :
    (Silmaril.Unicode.utf16Units c).flatMap (Silmaril.Unicode.unitBytes be) =
      Silmaril.Formats.Utf16.serialize (if be then .big else .little) (UTF16.encodeChar c) := by
  have hc := c.valid
  simp only [UInt32.isValidChar, Nat.isValidChar] at hc
  have hn : c.toNat < 0x110000 := by simp only [Char.toNat]; omega
  simp only [Silmaril.Unicode.utf16Units, UTF16.encodeChar, UTF16.encodeNat,
    Silmaril.Formats.Utf16.serialize]
  split <;> cases be <;>
    simp [Silmaril.Unicode.unitBytes, Silmaril.Formats.Utf16.unitBytes, UInt16.toNat_ofNat',
      ← UInt8.toNat_inj, UInt8.toNat_ofNat'] <;> omega

theorem utf16_eq_encodeBytes (be : Bool) (s : String) :
    Silmaril.Unicode.utf16 be s = UTF16.encodeBytes (if be then .big else .little) s.toList := by
  simp only [Silmaril.Unicode.utf16, UTF16.encodeBytes, UTF16.encodeChars,
    Silmaril.Formats.Utf16.serialize, List.flatMap_assoc]
  congr 1; funext c
  exact utf16Units_bytes be c

theorem utf16Dec_eq (be : Bool) : utf16Dec be = utf16BytesDec (if be then .big else .little) := by
  funext b
  apply Option.ext
  intro s
  simp only [utf16Dec, Silmaril.Unicode.utf16?_eq_some_iff, utf16_eq_encodeBytes, utf16BytesDec,
    Option.map_eq_some_iff]
  constructor
  · intro h; exact ⟨s.toList, UTF16.decodeBytes_eq_some_iff.mpr h.symm, String.ofList_toList⟩
  · rintro ⟨cs, h, rfl⟩
    rw [String.toList_ofList]; exact (UTF16.decodeBytes_eq_some_iff.mp h).symm

theorem uint32Char_eq : uint32Char = UTF32.decodeUnit? := by
  funext u
  simp only [uint32Char, natChar, UTF32.decodeUnit?]
  by_cases h : u.isValidChar
  · have h' : u.toNat.isValidChar := h
    simp only [h, dite_true, ite_true, Option.some.injEq]
    apply Char.ext
    apply UInt32.toNat_inj.mp
    simp [Char.ofNat, Char.ofNatAux, h']
  · have h' : ¬ u.toNat.isValidChar := h
    simp [h]

theorem natChar_eq (n : Nat) : natChar n = (CodePoint.ofNat? n).bind CodePoint.toChar? := by
  simp only [natChar, CodePoint.ofNat?]
  by_cases h1 : n < 0x110000
  · simp only [h1, dite_true, Option.bind_some, CodePoint.toChar?]
    by_cases h2 : IsSurrogate n
    · have : ¬ n.isValidChar := by simp only [Nat.isValidChar, IsSurrogate] at *; omega
      simp [h2, this]
    · have : n.isValidChar := by simp only [Nat.isValidChar, IsSurrogate] at *; omega
      simp [h2, this]
  · have : ¬ n.isValidChar := by simp only [Nat.isValidChar] at *; omega
    simp [h1, this]

theorem wtf8StrictDec_eq : wtf8StrictDec = utf8StrictDec := by
  funext b; simp [wtf8StrictDec, utf8StrictDec, WTF8.toScalars?_eq_decodeStrict]

theorem utf8Dec_le_wtf8LossyDec : PDec.of utf8Dec ≤ PDec.of wtf8LossyDec := by
  intro b s h
  have h := utf8Dec_eq_some_iff.mp h
  simp [wtf8LossyDec, h, WTF8.toScalarsLossy_encodeChars, String.ofList_toList]

/-! ## Renamings through `natChar` -/

theorem toNat_lt (c : Char) : c.toNat < 0x110000 := (CodePoint.ofChar c).lt

theorem natChar_val (cp : CodePoint) : natChar cp.val = cp.toChar? := by
  rw [natChar_eq]; simp [CodePoint.ofNat?, cp.lt]

theorem natChar_rejectedCode : natChar rejectedCode = none := by
  simp [natChar, rejectedCode, Nat.isValidChar]

theorem natChar_codeOrReject (o : Option CodePoint) :
    natChar (codeOrReject o) = o.bind CodePoint.toChar? := by
  cases o <;> simp [codeOrReject, natChar_val, natChar_rejectedCode]

theorem utf8Codeword_eq_natChar (b : List UInt8) :
    Decoders.utf8Codeword b = natChar (codeOrReject (utf8CPCodeword b)) := by
  rw [natChar_codeOrReject]
  unfold Decoders.utf8Codeword utf8CPCodeword exactlyOne UTF8.decodeOneStrict
  cases h : UTF8.decodeOne b with
  | none => rfl
  | some p =>
    obtain ⟨cp, r⟩ := p
    cases r <;> cases hc : cp.toChar? <;> simp [hc]

theorem encode_singleton16 (cp : CodePoint) : UTF16.encode [cp] = UTF16.encodeCP cp := by
  simp [UTF16.encode]

theorem pairFree_singleton (cp : CodePoint) : PairFree [cp] := rfl

theorem toCodePoints_eq_singleton {us : List UInt16} {c : Char} :
    UTF16.toCodePoints us = [CodePoint.ofChar c] ↔ us = UTF16.encodeChar c := by
  rw [UTF16.toCodePoints_eq_iff, encode_singleton16, ← UTF16.encodeChar_eq_encodeCP]
  exact ⟨fun h => h.2, fun h => ⟨pairFree_singleton _, h⟩⟩

theorem utf16Codeword_eq_natChar (us : List UInt16) :
    Decoders.utf16Codeword us = natChar (codeOrReject (utf16CPCodeword us)) := by
  apply Option.ext
  intro c
  rw [utf16Codeword_eq_some_iff, natChar_eq_some_iff, ← toCodePoints_eq_singleton]
  unfold utf16CPCodeword
  have hc := toNat_lt c
  cases h : UTF16.toCodePoints us with
  | nil => simp [single?, codeOrReject, rejectedCode]; omega
  | cons cp t =>
    cases t with
    | nil =>
      simp only [single?, codeOrReject, List.cons.injEq, and_true]
      constructor
      · rintro rfl; simp
      · intro h'; exact CodePoint.ext (by rw [CodePoint.val_ofChar]; exact h'.symm)
    | cons _ _ => simp [single?, codeOrReject, rejectedCode]; omega

theorem encodeCP_injective16 : Function.Injective UTF16.encodeCP := by
  intro a b h
  have ha := UTF16.toCodePoints_encode (pairFree_singleton a)
  have hb := UTF16.toCodePoints_encode (pairFree_singleton b)
  rw [encode_singleton16] at ha hb
  rw [h, hb] at ha
  exact (List.cons.inj ha).1.symm

theorem utf8OfNat_codeword (n : Nat) : Decoders.utf8Codeword (utf8OfNat n) = natChar n := by
  apply Option.ext
  intro c
  rw [utf8Codeword_eq_some_iff, natChar_eq_some_iff]
  have hc := toNat_lt c
  unfold utf8OfNat
  by_cases h : n < 0x110000
  · simp only [h, ↓reduceIte]
    constructor
    · intro he
      have := UTF8.encodeCP_injective (a₁ := ⟨n, h⟩) (a₂ := CodePoint.ofChar c) he
      have := congrArg CodePoint.val this
      simp at this; omega
    · rintro rfl; rfl
  · simp only [h, ↓reduceIte]
    constructor
    · intro he
      have h1 := UTF8.decodeNat_encodeNat hc []
      have h2 : UTF8.decodeNat [0xFF] = none := by decide
      rw [List.append_nil, UTF8.encodeChar] at *
      rw [← he] at h1; rw [h1] at h2; cases h2
    · intro he; omega

theorem utf16OfNat_codeword (n : Nat) : Decoders.utf16Codeword (utf16OfNat n) = natChar n := by
  apply Option.ext
  intro c
  rw [utf16Codeword_eq_some_iff, natChar_eq_some_iff]
  have hc := toNat_lt c
  unfold utf16OfNat
  by_cases h : n < 0x110000
  · simp only [h, ↓reduceIte]
    constructor
    · intro he
      have := encodeCP_injective16 (a₁ := ⟨n, h⟩) (a₂ := CodePoint.ofChar c) he
      have := congrArg CodePoint.val this
      simp at this; omega
    · rintro rfl; rfl
  · simp only [h, ↓reduceIte]
    constructor
    · intro he
      have : UTF16.encodeChar c ≠ [] := by
        unfold UTF16.encodeChar UTF16.encodeNat; split <;> simp
      exact absurd he.symm this
    · intro he; omega

theorem utf32OfNat_unit (n : Nat) : uint32Char (utf32OfNat n) = natChar n := by
  unfold uint32Char utf32OfNat
  by_cases h : n < 0x110000
  · simp only [h, ↓reduceIte, UInt32.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega)]
  · simp only [h, ↓reduceIte]
    have h1 : natChar n = none := by simp [natChar, Nat.isValidChar]; omega
    rw [h1]; rfl

theorem utf32UnitDec_eq : utf32UnitDec = uint32CharDec := by
  simp only [utf32UnitDec, uint32CharDec, uint32Char_eq]

/-! ## Byte order -/

theorem utf16ByteCodeword_serialize (e : Endian) (us : List UInt16) :
    utf16ByteCodeword e (Silmaril.Formats.Utf16.serialize e us) = Decoders.utf16Codeword us := by
  simp [utf16ByteCodeword, Silmaril.Formats.Utf16.units_eq_some_iff.mpr rfl]

theorem utf16ByteCodeword_eq_some_iff {e : Endian} {b : List UInt8} {c : Char} :
    utf16ByteCodeword e b = some c ↔
      b = Silmaril.Formats.Utf16.serialize e (UTF16.encodeChar c) := by
  unfold utf16ByteCodeword
  constructor
  · intro h
    cases hu : Silmaril.Formats.Utf16.units e b with
    | none => simp [hu] at h
    | some us =>
      simp only [hu, Option.bind_some] at h
      rw [Silmaril.Formats.Utf16.units_eq_some_iff.mp hu, utf16Codeword_eq_some_iff.mp h]
  · rintro rfl
    simp [Silmaril.Formats.Utf16.units_eq_some_iff.mpr rfl, utf16Codeword_eq_some_iff]

theorem utf32ByteCodeword_unitBytes (e : Endian) (u : UInt32) :
    utf32ByteCodeword e (UTF32.unitBytes e u) = UTF32.decodeUnit? u := by
  have : UTF32.unitBytes e u = UTF32.serialize e [u] := by simp [UTF32.serialize]
  simp [utf32ByteCodeword, this, UTF32.units_serialize, single?]

/-! ## Whole text from codewords -/

theorem partialCharsToText_of_dec (X : PCharDecoder) (enc : Char → X.Src)
    (h : ∀ c, X.dec (enc c) = some c) (cs : List Char) :
    (partialCharsToText.obj X).dec (cs.map enc) = some (String.ofList cs) := by
  show concatOpt (fun a => (X.dec a).map String.singleton) (cs.map enc) = _
  rw [concatOpt_map]
  have : ((fun a => (X.dec a).map String.singleton) ∘ enc) =
      fun c => some (String.singleton c) := by
    funext c; simp [h]
  rw [this, concatOpt_some, concat_singleton_eq_ofList, List.map_id']

theorem utf8StrictDec_encodeChars (cs : List Char) :
    utf8StrictDec (UTF8.encodeChars cs) = some (String.ofList cs) := by
  simp [utf8StrictDec, UTF8.decodeStrict_eq_some_iff.mpr rfl]

/-! ## Canonical domains -/

theorem domMap_ren_mem {X Y : PCharDecoder} (f : X ⟶ Y) (a : Dom X) :
    (Y.dec (f.ren a.1)).isSome := by
  rw [f.comm]; exact a.2

theorem domMap_comm {X Y : PCharDecoder} (f : X ⟶ Y) (a : Dom X) :
    (Y.dec (f.ren a.1)).get (domMap_ren_mem f a) = (X.dec a.1).get a.2 := by
  apply Option.some_injective
  rw [Option.some_get, Option.some_get]; exact f.comm a.1

theorem domDec_injective {X : PCharDecoder} (h : InjOnDom X.dec) :
    Function.Injective (domDec X).dec := by
  intro a b hab
  have hab' : (X.dec a.1).get a.2 = (X.dec b.1).get b.2 := hab
  exact Subtype.ext (h (Option.some_get a.2).symm
    ((Option.some_get b.2).symm.trans (congrArg some hab'.symm)))

theorem injOnDom_utf8Codeword : InjOnDom Decoders.utf8Codeword := by
  intro s s' c h1 h2
  rw [utf8Codeword_eq_some_iff] at h1 h2; rw [h1, h2]

theorem injOnDom_utf16Codeword : InjOnDom Decoders.utf16Codeword := by
  intro s s' c h1 h2
  rw [utf16Codeword_eq_some_iff] at h1 h2; rw [h1, h2]

theorem injOnDom_uint32Char : InjOnDom uint32Char := by
  intro s s' c h1 h2
  rw [uint32Char_eq, UTF32.decodeUnit?_eq_some_iff] at h1 h2; rw [h1, h2]

/-! ## WTF-8 and WTF-16 -/

theorem wtf8_decode?_ofWTF16 (us : List UInt16) :
    WTF8.decode? (WTF8.ofWTF16 us) = some (UTF16.toCodePoints us) :=
  WTF8.decode?_eq_some_iff.mpr ⟨UTF16.pairFree_toCodePoints us, rfl⟩

theorem wtf8ToWtf16_preserves :
    Extends WTF8.decode? (fun bs => some (UTF16.toCodePoints ((WTF8.toWTF16? bs).getD []))) := by
  intro bs cps h
  have hp := (WTF8.decode?_eq_some_iff.mp h).1
  simp [WTF8.toWTF16?, h, UTF16.toCodePoints_encode hp]

theorem wtf8Dec_reject : WTF8.decode? [0xFF] = none := by decide

theorem isEmpty_wtf8Dec_hom_wtf16Dec : IsEmpty (wtf8Dec ⟶ wtf16Dec) :=
  ⟨fun f => by
    have h := f.comm [0xFF]
    rw [show wtf8Dec.dec [0xFF] = none from wtf8Dec_reject] at h
    cases h⟩

/-! ## Punycode -/

theorem punycodeTextDec_encodeChars (cs : List Char) :
    punycodeTextDec.dec (Punycode.encodeChars cs) = some (String.ofList cs) := by
  simp [punycodeTextDec, Punycode.decodeChars?_encodeChars]

end Silmaril.Proofs.Formats.Unicode.TextDecoder

end
