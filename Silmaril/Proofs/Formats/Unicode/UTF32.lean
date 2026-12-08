module

public import Silmaril.Formats.Unicode.UTF32.Defs
public import Silmaril.Proofs.Formats.Unicode.CodePoint

/-! Proofs for `Silmaril.Formats.Unicode.UTF32.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.Unicode.UTF32

open Silmaril.Formats.Unicode Silmaril.Formats.Unicode.UTF32
open Silmaril.Formats.Utf16 (Endian)
open Silmaril.Proofs.Formats.Unicode.CodePoint

theorem ite_neg' {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) : ite c a b = b := by
  simp [h]

theorem toNat_ofNat8 {k : Nat} (h : k < 256) : (UInt8.ofNat k).toNat = k := by
  simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem toNat_ofNat32 {k : Nat} (h : k < 2 ^ 32) : (UInt32.ofNat k).toNat = k := by
  simp only [UInt32.toNat_ofNat']; omega

theorem encodeChar_eq_encodeNat (c : Char) : encodeChar c = encodeNat c.toNat := by
  apply UInt32.toNat_inj.mp
  rw [encodeNat, toNat_ofNat32 (Nat.lt_trans (charToNat_valid c |>.elim
    (fun h => Nat.lt_trans h (by decide)) (fun h => h.2)) (by decide))]
  rfl

theorem decodeUnit?_eq_some_iff {u : UInt32} {c : Char} : decodeUnit? u = some c ↔ u = c.val := by
  unfold decodeUnit?
  split
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl; rfl
    · rintro rfl; rfl
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    rintro rfl; exact h c.valid

theorem decode?_eq_some_iff {us : List UInt32} {cs : List Char} :
    decode? us = some cs ↔ us = encodeChars cs := by
  unfold decode? encodeChars
  induction us generalizing cs with
  | nil => cases cs <;> simp
  | cons u us ih =>
    cases cs with
    | nil =>
      simp only [List.mapM_cons, List.map_nil, reduceCtorEq, iff_false]
      cases decodeUnit? u <;> cases (us.mapM decodeUnit?) <;> simp
    | cons c cs =>
      simp only [List.mapM_cons, List.map_cons, List.cons.injEq]
      rw [← ih, encodeChar, ← decodeUnit?_eq_some_iff]
      cases decodeUnit? u <;> cases (us.mapM decodeUnit?) <;> simp

theorem readUnit_unitBytes (e : Endian) (u : UInt32) :
    (match unitBytes e u with
      | [a, b, c, d] => readUnit e a b c d
      | _ => 0) = u := by
  have := u.toNat_lt
  apply UInt32.toNat_inj.mp
  cases e <;>
  · simp only [unitBytes, readUnit]
    rw [toNat_ofNat8 (by omega), toNat_ofNat8 (by omega), toNat_ofNat8 (by omega),
      toNat_ofNat8 (by omega), toNat_ofNat32 (by omega)]
    omega

theorem unitBytes_readUnit (e : Endian) (a b c d : UInt8) :
    unitBytes e (readUnit e a b c d) = [a, b, c, d] := by
  have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := d.toNat_lt
  cases e <;>
  · simp only [unitBytes, readUnit, List.cons.injEq, and_true, ← UInt8.toNat_inj]
    rw [toNat_ofNat32 (by omega)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [toNat_ofNat8 (by omega)] <;> omega

theorem units_serialize (e : Endian) (us : List UInt32) : units e (serialize e us) = some us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    have h := readUnit_unitBytes e u
    simp only [serialize, List.flatMap_cons] at ih ⊢
    cases e <;>
    · simp only [unitBytes, List.cons_append, List.nil_append] at h ⊢
      rw [units, ih, h]; rfl

theorem units_eq_some {e : Endian} :
    ∀ {bs : List UInt8} {us : List UInt32}, units e bs = some us → bs = serialize e us
  | [], us, h => by simp only [units, Option.some.injEq] at h; subst h; rfl
  | [_], _, h => by simp [units] at h
  | [_, _], _, h => by simp [units] at h
  | [_, _, _], _, h => by simp [units] at h
  | a :: b :: c :: d :: t, us, h => by
    simp only [units, Option.map_eq_some_iff] at h
    obtain ⟨us', h', rfl⟩ := h
    simp only [serialize, List.flatMap_cons, unitBytes_readUnit]
    rw [units_eq_some h']; rfl

theorem units_eq_some_iff {e : Endian} {bs : List UInt8} {us : List UInt32} :
    units e bs = some us ↔ bs = serialize e us :=
  ⟨units_eq_some, fun h => h ▸ units_serialize e us⟩

theorem decodeBytes_eq_some_iff {e : Endian} {bs : List UInt8} {cs : List Char} :
    decodeBytes e bs = some cs ↔ bs = encodeBytes e cs := by
  unfold decodeBytes encodeBytes
  constructor
  · intro h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨us, h1, h2⟩ := h
    rw [units_eq_some h1, decode?_eq_some_iff.mp h2]
  · rintro rfl
    rw [units_serialize, Option.bind_some, decode?_eq_some_iff]

theorem decodeScheme_encodeSchemeBOM (e : Endian) (cs : List Char) :
    decodeScheme (encodeSchemeBOM e cs) = some cs := by
  cases e <;> simp [decodeScheme, encodeSchemeBOM, bom, decodeBytes_eq_some_iff]

/-- Without a byte-order mark, big-endian UTF-32 reads back under the UTF-32 scheme exactly when
the text does not start with `U+FEFF`. -/
theorem decodeScheme_encodeBytes_big {cs : List Char} (h : cs.head? ≠ some '\uFEFF') :
    decodeScheme (encodeBytes .big cs) = some cs := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    simp only [List.head?_cons, ne_eq, Option.some.injEq] at h
    have hv := charToNat_valid c
    have h1 : c.toNat ≠ 0xFEFF := fun e => h (Char.toNat_inj.mp (by rw [e]; rfl))
    have ht : (encodeBytes .big (c :: cs)).take 4 = unitBytes .big c.val := by
      simp [encodeBytes, encodeChars, serialize, encodeChar, unitBytes]
    have hne : ∀ m : List UInt8, m = bom .big ∨ m = bom .little →
        (encodeBytes .big (c :: cs)).take 4 ≠ m := by
      intro m hm heq
      rw [ht] at heq
      have e0 : c.val.toNat = c.toNat := rfl
      simp only [unitBytes, e0] at heq
      rcases hm with rfl | rfl <;>
        simp only [bom, List.cons.injEq, ← UInt8.toNat_inj, UInt8.toNat_ofNat',
          UInt8.reduceToNat, and_true] at heq <;> omega
    unfold decodeScheme
    rw [ite_neg' (hne _ (.inl rfl)), ite_neg' (hne _ (.inr rfl)), decodeBytes_eq_some_iff]

end Silmaril.Proofs.Formats.Unicode.UTF32

end
