module

public import Silmaril.Wasm.Wax.Full.Parse.Fields.Defs

namespace Silmaril.Proofs.Wasm.Wax.Full.Parse.Fields

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse.Fields

/-- Joining disjoint groups of payload bits is addition. -/
private theorem joinBits (i : Nat) {a b : Nat} (h : b < 2^i) :
    (a <<< i ||| b) = a * 2^i + b := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]

private theorem two (v : Nat) (h₁ : 127 < v) (h₂ : v ≤ 2047) :
    Utf8.checkTwo (v / 64 % 32 + 192) (v % 64 + 128) = some v := by
  unfold Utf8.checkTwo
  rw [joinBits 6] <;> simp [Utf8.inRange] <;> omega

private theorem three (v : Nat) (h₁ : 2047 < v) (h₂ : v ≤ 65535) (hv : v.isValidChar) :
    Utf8.checkThree (v / 4096 % 16 + 224) (v / 64 % 64 + 128) (v % 64 + 128) = some v := by
  have pack : (((v / 4096 % 16 + 224) % 16) <<< 12 ||| ((v / 64 % 64 + 128) % 64) <<< 6 |||
      (v % 64 + 128) % 64) = v := by
    rw [Nat.or_assoc, joinBits 6, joinBits 12]
    all_goals omega
  unfold Nat.isValidChar at hv
  simp only [Utf8.checkThree, pack]
  simp [Utf8.inRange]
  split <;> omega

private theorem four (v : Nat) (h₁ : 65535 < v) (h₂ : v < 1114112) :
    Utf8.checkFour (v / 262144 % 8 + 240) (v / 4096 % 64 + 128)
      (v / 64 % 64 + 128) (v % 64 + 128) = some v := by
  have pack : (((v / 262144 % 8 + 240) % 8) <<< 18 ||| ((v / 4096 % 64 + 128) % 64) <<< 12 |||
      ((v / 64 % 64 + 128) % 64) <<< 6 ||| (v % 64 + 128) % 64) = v := by
    rw [Nat.or_assoc, Nat.or_assoc, joinBits 6, joinBits 12, joinBits 18]
    all_goals omega
  simp only [Utf8.checkFour, pack]
  simp [Utf8.inRange]
  split <;> try split
  all_goals omega

variable {b : ByteArray} {i : Nat} {cs : List Char}

private theorem loadByte {xs : List UInt8} (h : b.data.toList.drop i = xs) (k : Nat)
    (hk : k < xs.length) : (b.get! (i+k)).toNat = xs[k].toNat := by
  have len := congrArg List.length h
  simp at len
  have hi : i+k < b.size := by omega
  have get : b.data.toList[i+k]? = some xs[k] := by
    rw [← List.getElem?_drop, h, List.getElem?_eq_getElem hk]
  simp [hi] at get
  simp [ByteArray.get!, hi, get]

/-- One standard UTF-8 encoding in an arbitrary byte context. The four
widths are checked against the production lead and continuation byte guards. -/
private theorem scalar (c : Char) {rest : List UInt8}
    (h : b.data.toList.drop i = String.utf8EncodeChar c ++ rest) (hi : i < b.size) :
    Utf8.width (b.get i hi).toNat = some c.utf8Size ∧ Utf8.next b i c.utf8Size = some c.toNat := by
  have valid : c.toNat < 55296 ∨ 57343 < c.toNat ∧ c.toNat < 1114112 := c.valid
  have eq : b.get i hi = b.get! (i+0) := by simp [ByteArray.get!, ByteArray.get, hi]
  rw [eq, ← String.length_utf8EncodeChar]
  simp only [String.utf8EncodeChar, Char.toNat_val] at h ⊢
  repeat' split at h
  all_goals
    have len := congrArg List.length h
    simp at len
    simp only [*, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd, Utf8.next]
    rw [ite_eq_left (by omega)]
    rw [loadByte h 0 (by simp)]
    try rw [loadByte h 1 (by simp)]
    try rw [loadByte h 2 (by simp)]
    try rw [loadByte h 3 (by simp)]
    simp only [List.cons_append, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ,
      UInt8.toNat_ofNat']
    simp (disch := omega) only [Nat.mod_eq_of_lt (b := 256)]
    constructor
    · simp [Utf8.width] <;> (repeat' split) <;> omega
  · trivial
  · exact two c.toNat (by omega) (by omega)
  · exact three c.toNat (by omega) (by omega) valid
  · exact four c.toNat (by omega) (by omega)

private theorem decodeFrom (h : b.data.toList.drop i = cs.flatMap String.utf8EncodeChar)
    (acc : Array (Char × Nat)) :
    decodeUtf8.go b i acc = .ok (acc.toList ++ indexed i cs).toArray := by
  induction cs generalizing i acc with
  | nil =>
    have len := congrArg List.length h
    simp at len
    rw [decodeUtf8.go, dite_eq_right (by omega)]
    simp [indexed]
  | cons c cs ih =>
    rw [List.flatMap_cons] at h
    have len := congrArg List.length h
    simp at len
    have pos := c.utf8Size_pos
    have hi : i < b.size := by omega
    obtain ⟨hw,hn⟩ := scalar c h hi
    have tail : b.data.toList.drop (i+c.utf8Size) = cs.flatMap String.utf8EncodeChar := by
      rw [← List.drop_drop, h, ← String.length_utf8EncodeChar, List.drop_left]
    rw [decodeUtf8.go, dite_eq_left hi, hw]
    simp only [hn, pos, ↓reduceIte, Char.ofNat_toNat, ih tail, Array.toList_push, indexed,
      List.append_assoc, List.singleton_append]

private theorem offset (pre post : List Char) (i : Nat) :
    (((indexed i (pre ++ post)).map Prod.snd)[pre.length]?).getD
      (i + ((pre ++ post).flatMap String.utf8EncodeChar).length) =
    i + (pre.flatMap String.utf8EncodeChar).length := by
  induction pre generalizing i with
  | nil => cases post <;> simp [indexed]
  | cons c pre ih =>
    simpa [indexed, Nat.add_assoc] using ih (i+c.utf8Size)

private theorem off (pre post : List Char) :
    (source (pre ++ post)).off pre.length = (pre.flatMap String.utf8EncodeChar).length := by
  simpa [source, LexSource.off] using offset pre post 0

public theorem loc (pre literal post : List Char) :
    (source (pre ++ literal ++ post)).loc pre.length (pre.length + literal.length) =
      ⟨(pre.flatMap String.utf8EncodeChar).length,
        (pre.flatMap String.utf8EncodeChar).length + (literal.flatMap String.utf8EncodeChar).length⟩ := by
  rw [LexSource.loc, ← List.length_append, off, List.append_assoc, off]
  simp

public theorem decode (h : b.data.toList = cs.flatMap String.utf8EncodeChar) :
    decodeUtf8 b = .ok (indexed 0 cs).toArray := by
  simpa [decodeUtf8] using decodeFrom (b := b) (i := 0) (cs := cs) (by simpa using h) #[]

end Silmaril.Proofs.Wasm.Wax.Full.Parse.Fields
