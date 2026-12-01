module

public import Silmaril.Prelude.Words.Defs
import Silmaril.Proofs.Prelude.Words.Basic
import Init.Data.List.Lemmas

/-! # Kernel word sequences: theorems

Operations of `Silmaril.KTokens` and `Silmaril.Words` specified against `toList`.
Roundtrip laws, indexing, update correctness, and byte-conversion laws.

## Reference update laws (`Words.update`, O(n) list rebuild, Words-local)
Not added to the `KTokens` namespace to avoid conflicting with #6697 (window/splice).
- `Words.toList_update`: `(Words.update t i v).toList = t.toList.set i v`
- `Words.get?_update_eq`: `(Words.update t i v).get? i = some v` when `i < t.size`
- `Words.get?_update_ne`: `(Words.update t i v).get? j = t.get? j` when `i ≠ j`
- `Words.size_update`: `(Words.update t i v).size = t.size`

## Per-word-type byte-converter roundtrips
- `Words.ofBytesLE16_toBytesLE16` / `toBytesLE16_ofBytesLE16` (and BE counterparts)
- `Words.ofBytesLE32_toBytesLE32` / `toBytesLE32_ofBytesLE32` (and BE)
- `Words.ofBytesLE64_toBytesLE64` / `toBytesLE64_ofBytesLE64` (and BE)

## `WordBytes` class roundtrips
- `Words.toBytesLE_length_UInt16/32/64`: `(WordBytes.toBytesLE w).length = byteWidth`
- `Words.toBytesBE_length_UInt16/32/64`: same for BE
- `Words.ofBytesLE_toBytesLE_UInt16/32/64`: pack → unpack is identity
- `Words.toBytesLE_ofBytesLE_UInt16/32/64`: unpack → pack recovers bytes (exact-length input)
- Analogous `BE` variants

## Word-sequence byte roundtrips
- `Words.length_toBytesLE_UInt16/32/64`: `(Words.toBytesLE ws).length = ws.size * byteWidth`
- `Words.ofBytesLE?_toBytesLE_UInt16/32/64`: converting words → bytes → words gives `some ws`
- `Words.toBytesLE_ofBytesLE?_some_UInt16/32/64`: aligned bytes survive roundtrip
- `Words.ofBytesLE?_none`: non-aligned input gives `none`
- `Words.get?_ofBytesLE?_eq`: indexing commutes with byte conversion

## Note on `byteLength` / `bitLength`
These are `ws.size * byteWidth` and `ws.size * byteWidth * 8`. Both are always
multiples of `byteWidth * 8`.
-/

@[expose] public section

namespace Silmaril

open Words Silmaril.Proofs.Prelude.Words

/-! ## `Words.update` theorems (reference O(n) update, Words-local)

`KTokens.update` is intentionally **not** added to the shared `KTokens` namespace while
PR #6697 (window/splice) is in flight. These theorems are over `Words.update` only. -/

@[simp] theorem Words.toList_update {τ : Type}
    (tokens : KTokens τ) (i : Nat) (v : τ) :
    (Words.update tokens i v).toList = tokens.toList.set i v :=
  KTokens.toList_ofList _

theorem Words.get?_update_eq {τ : Type}
    (tokens : KTokens τ) (i : Nat) (v : τ) (h : i < tokens.size) :
    (Words.update tokens i v).get? i = some v := by
  rw [KTokens.get?_eq, Words.toList_update]
  have hi : i < tokens.toList.length := by rwa [← KTokens.size_eq]
  suffices ∀ (l : List τ) (j : Nat), j < l.length → (l.set j v)[j]? = some v from
    this tokens.toList i hi
  intro l j hj
  induction l generalizing j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons _ xs ih =>
    cases j with
    | zero => rfl
    | succ k => exact ih k (Nat.lt_of_succ_lt_succ hj)

theorem Words.get?_update_ne {τ : Type}
    (tokens : KTokens τ) (i j : Nat) (v : τ) (h : i ≠ j) :
    (Words.update tokens i v).get? j = tokens.get? j := by
  rw [KTokens.get?_eq, Words.toList_update, KTokens.get?_eq]
  rw [List.getElem?_set_ne h]

theorem Words.size_update {τ : Type}
    (tokens : KTokens τ) (i : Nat) (v : τ) :
    (Words.update tokens i v).size = tokens.size := by
  simp [KTokens.size_eq, List.length_set]

/-! ## 16-bit individual roundtrips -/

theorem Words.ofBytesLE16_toBytesLE16 (w : UInt16) :
    ofBytesLE16 (toBytesLE16 w).1 (toBytesLE16 w).2 = w :=
  Silmaril.Proofs.Prelude.Words.ofBytesLE16_toBytesLE16 w

theorem Words.toBytesLE16_ofBytesLE16 (b0 b1 : UInt8) :
    toBytesLE16 (ofBytesLE16 b0 b1) = (b0, b1) :=
  Silmaril.Proofs.Prelude.Words.toBytesLE16_ofBytesLE16 b0 b1

theorem Words.ofBytesBE16_toBytesBE16 (w : UInt16) :
    ofBytesBE16 (toBytesBE16 w).1 (toBytesBE16 w).2 = w :=
  Silmaril.Proofs.Prelude.Words.ofBytesBE16_toBytesBE16 w

theorem Words.toBytesBE16_ofBytesBE16 (b0 b1 : UInt8) :
    toBytesBE16 (ofBytesBE16 b0 b1) = (b0, b1) :=
  Silmaril.Proofs.Prelude.Words.toBytesBE16_ofBytesBE16 b0 b1

/-! ## 32-bit individual roundtrips -/

theorem Words.ofBytesLE32_toBytesLE32 (w : UInt32) :
    ofBytesLE32 (toBytesLE32 w).1 (toBytesLE32 w).2.1
      (toBytesLE32 w).2.2.1 (toBytesLE32 w).2.2.2 = w :=
  Silmaril.Proofs.Prelude.Words.ofBytesLE32_toBytesLE32 w

theorem Words.toBytesLE32_ofBytesLE32 (b0 b1 b2 b3 : UInt8) :
    toBytesLE32 (ofBytesLE32 b0 b1 b2 b3) = (b0, b1, b2, b3) :=
  Silmaril.Proofs.Prelude.Words.toBytesLE32_ofBytesLE32 b0 b1 b2 b3

theorem Words.ofBytesBE32_toBytesBE32 (w : UInt32) :
    ofBytesBE32 (toBytesBE32 w).1 (toBytesBE32 w).2.1
      (toBytesBE32 w).2.2.1 (toBytesBE32 w).2.2.2 = w :=
  Silmaril.Proofs.Prelude.Words.ofBytesBE32_toBytesBE32 w

theorem Words.toBytesBE32_ofBytesBE32 (b0 b1 b2 b3 : UInt8) :
    toBytesBE32 (ofBytesBE32 b0 b1 b2 b3) = (b0, b1, b2, b3) :=
  Silmaril.Proofs.Prelude.Words.toBytesBE32_ofBytesBE32 b0 b1 b2 b3

/-! ## 64-bit individual roundtrips -/

theorem Words.ofBytesLE64_toBytesLE64 (w : UInt64) :
    ofBytesLE64 (toBytesLE64 w).1 (toBytesLE64 w).2.1 (toBytesLE64 w).2.2.1
      (toBytesLE64 w).2.2.2.1 (toBytesLE64 w).2.2.2.2.1 (toBytesLE64 w).2.2.2.2.2.1
      (toBytesLE64 w).2.2.2.2.2.2.1 (toBytesLE64 w).2.2.2.2.2.2.2 = w :=
  Silmaril.Proofs.Prelude.Words.ofBytesLE64_toBytesLE64 w

theorem Words.toBytesLE64_ofBytesLE64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    toBytesLE64 (ofBytesLE64 b0 b1 b2 b3 b4 b5 b6 b7) = (b0, b1, b2, b3, b4, b5, b6, b7) :=
  Silmaril.Proofs.Prelude.Words.toBytesLE64_ofBytesLE64 b0 b1 b2 b3 b4 b5 b6 b7

theorem Words.ofBytesBE64_toBytesBE64 (w : UInt64) :
    ofBytesBE64 (toBytesBE64 w).1 (toBytesBE64 w).2.1 (toBytesBE64 w).2.2.1
      (toBytesBE64 w).2.2.2.1 (toBytesBE64 w).2.2.2.2.1 (toBytesBE64 w).2.2.2.2.2.1
      (toBytesBE64 w).2.2.2.2.2.2.1 (toBytesBE64 w).2.2.2.2.2.2.2 = w :=
  Silmaril.Proofs.Prelude.Words.ofBytesBE64_toBytesBE64 w

theorem Words.toBytesBE64_ofBytesBE64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    toBytesBE64 (ofBytesBE64 b0 b1 b2 b3 b4 b5 b6 b7) = (b0, b1, b2, b3, b4, b5, b6, b7) :=
  Silmaril.Proofs.Prelude.Words.toBytesBE64_ofBytesBE64 b0 b1 b2 b3 b4 b5 b6 b7

/-! ## `WordBytes` instance roundtrip laws -/

theorem Words.toBytesLE_length_UInt16 (w : UInt16) :
    (WordBytes.toBytesLE (W := UInt16) w).length = 2 :=
  Silmaril.Proofs.Prelude.Words.toBytesLE_length_UInt16 w

theorem Words.toBytesLE_length_UInt32 (w : UInt32) :
    (WordBytes.toBytesLE (W := UInt32) w).length = 4 :=
  Silmaril.Proofs.Prelude.Words.toBytesLE_length_UInt32 w

theorem Words.toBytesLE_length_UInt64 (w : UInt64) :
    (WordBytes.toBytesLE (W := UInt64) w).length = 8 :=
  Silmaril.Proofs.Prelude.Words.toBytesLE_length_UInt64 w

theorem Words.toBytesBE_length_UInt16 (w : UInt16) :
    (WordBytes.toBytesBE (W := UInt16) w).length = 2 :=
  Silmaril.Proofs.Prelude.Words.toBytesBE_length_UInt16 w

theorem Words.toBytesBE_length_UInt32 (w : UInt32) :
    (WordBytes.toBytesBE (W := UInt32) w).length = 4 :=
  Silmaril.Proofs.Prelude.Words.toBytesBE_length_UInt32 w

theorem Words.toBytesBE_length_UInt64 (w : UInt64) :
    (WordBytes.toBytesBE (W := UInt64) w).length = 8 :=
  Silmaril.Proofs.Prelude.Words.toBytesBE_length_UInt64 w

theorem Words.ofBytesLE_toBytesLE_UInt16 (w : UInt16) :
    WordBytes.ofBytesLE (W := UInt16) (WordBytes.toBytesLE w) = w :=
  Silmaril.Proofs.Prelude.Words.ofBytesLE_toBytesLE_UInt16 w

theorem Words.ofBytesLE_toBytesLE_UInt32 (w : UInt32) :
    WordBytes.ofBytesLE (W := UInt32) (WordBytes.toBytesLE w) = w :=
  Silmaril.Proofs.Prelude.Words.ofBytesLE_toBytesLE_UInt32 w

theorem Words.ofBytesLE_toBytesLE_UInt64 (w : UInt64) :
    WordBytes.ofBytesLE (W := UInt64) (WordBytes.toBytesLE w) = w :=
  Silmaril.Proofs.Prelude.Words.ofBytesLE_toBytesLE_UInt64 w

theorem Words.toBytesLE_ofBytesLE_UInt16 (bs : List UInt8) (h : bs.length = 2) :
    WordBytes.toBytesLE (W := UInt16) (WordBytes.ofBytesLE bs) = bs :=
  Silmaril.Proofs.Prelude.Words.toBytesLE_ofBytesLE_UInt16 bs h

theorem Words.toBytesLE_ofBytesLE_UInt32 (bs : List UInt8) (h : bs.length = 4) :
    WordBytes.toBytesLE (W := UInt32) (WordBytes.ofBytesLE bs) = bs :=
  Silmaril.Proofs.Prelude.Words.toBytesLE_ofBytesLE_UInt32 bs h

theorem Words.toBytesLE_ofBytesLE_UInt64 (bs : List UInt8) (h : bs.length = 8) :
    WordBytes.toBytesLE (W := UInt64) (WordBytes.ofBytesLE bs) = bs :=
  Silmaril.Proofs.Prelude.Words.toBytesLE_ofBytesLE_UInt64 bs h

theorem Words.ofBytesBE_toBytesBE_UInt16 (w : UInt16) :
    WordBytes.ofBytesBE (W := UInt16) (WordBytes.toBytesBE w) = w :=
  Silmaril.Proofs.Prelude.Words.ofBytesBE_toBytesBE_UInt16 w

theorem Words.ofBytesBE_toBytesBE_UInt32 (w : UInt32) :
    WordBytes.ofBytesBE (W := UInt32) (WordBytes.toBytesBE w) = w :=
  Silmaril.Proofs.Prelude.Words.ofBytesBE_toBytesBE_UInt32 w

theorem Words.ofBytesBE_toBytesBE_UInt64 (w : UInt64) :
    WordBytes.ofBytesBE (W := UInt64) (WordBytes.toBytesBE w) = w :=
  Silmaril.Proofs.Prelude.Words.ofBytesBE_toBytesBE_UInt64 w

theorem Words.toBytesBE_ofBytesBE_UInt16 (bs : List UInt8) (h : bs.length = 2) :
    WordBytes.toBytesBE (W := UInt16) (WordBytes.ofBytesBE bs) = bs :=
  Silmaril.Proofs.Prelude.Words.toBytesBE_ofBytesBE_UInt16 bs h

theorem Words.toBytesBE_ofBytesBE_UInt32 (bs : List UInt8) (h : bs.length = 4) :
    WordBytes.toBytesBE (W := UInt32) (WordBytes.ofBytesBE bs) = bs :=
  Silmaril.Proofs.Prelude.Words.toBytesBE_ofBytesBE_UInt32 bs h

theorem Words.toBytesBE_ofBytesBE_UInt64 (bs : List UInt8) (h : bs.length = 8) :
    WordBytes.toBytesBE (W := UInt64) (WordBytes.ofBytesBE bs) = bs :=
  Silmaril.Proofs.Prelude.Words.toBytesBE_ofBytesBE_UInt64 bs h

/-! ## Word-sequence byte-length law -/

/-- The byte length of `Words.toBytesLE ws` is exactly `ws.size * 2`. -/
theorem Words.length_toBytesLE_UInt16 (words : KWord16) :
    (toBytesLE words).length = words.size * 2 := by
  rw [toBytesLE, KTokens.size_eq]
  generalize words.toList = l
  induction l with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.length_cons, List.length_append,
               toBytesLE_length_UInt16, ih]
    omega

/-- The byte length of `Words.toBytesLE ws` is exactly `ws.size * 4`. -/
theorem Words.length_toBytesLE_UInt32 (words : KWord32) :
    (toBytesLE words).length = words.size * 4 := by
  rw [toBytesLE, KTokens.size_eq]
  generalize words.toList = l
  induction l with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.length_cons, List.length_append,
               toBytesLE_length_UInt32, ih]
    omega

/-- The byte length of `Words.toBytesLE ws` is exactly `ws.size * 8`. -/
theorem Words.length_toBytesLE_UInt64 (words : KWord64) :
    (toBytesLE words).length = words.size * 8 := by
  rw [toBytesLE, KTokens.size_eq]
  generalize words.toList = l
  induction l with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.length_cons, List.length_append,
               toBytesLE_length_UInt64, ih]
    omega

/-! ## Word-sequence roundtrip laws -/

/-- Converting words → bytes → words roundtrips for `UInt16`. -/
theorem Words.ofBytesLE?_toBytesLE_UInt16 (words : KWord16) :
    ofBytesLE? (toBytesLE words) = some words := by
  have hbw : WordBytes.byteWidth UInt16 = 2 := rfl
  have hcond : (toBytesLE words).length % WordBytes.byteWidth UInt16 = 0 := by
    rw [length_toBytesLE_UInt16, hbw]; omega
  simp only [ofBytesLE?, hcond, ite_true]
  congr 1
  rw [toBytesLE, toWordListLE_flatMap_toBytesLE
      ofBytesLE_toBytesLE_UInt16 toBytesLE_length_UInt16 words.toList,
      KTokens.ofList_toList]

/-- Converting words → bytes → words roundtrips for `UInt32`. -/
theorem Words.ofBytesLE?_toBytesLE_UInt32 (words : KWord32) :
    ofBytesLE? (toBytesLE words) = some words := by
  have hbw : WordBytes.byteWidth UInt32 = 4 := rfl
  have hcond : (toBytesLE words).length % WordBytes.byteWidth UInt32 = 0 := by
    rw [length_toBytesLE_UInt32, hbw]; omega
  simp only [ofBytesLE?, hcond, ite_true]
  congr 1
  rw [toBytesLE, toWordListLE_flatMap_toBytesLE
      ofBytesLE_toBytesLE_UInt32 toBytesLE_length_UInt32 words.toList,
      KTokens.ofList_toList]

/-- Converting words → bytes → words roundtrips for `UInt64`. -/
theorem Words.ofBytesLE?_toBytesLE_UInt64 (words : KWord64) :
    ofBytesLE? (toBytesLE words) = some words := by
  have hbw : WordBytes.byteWidth UInt64 = 8 := rfl
  have hcond : (toBytesLE words).length % WordBytes.byteWidth UInt64 = 0 := by
    rw [length_toBytesLE_UInt64, hbw]; omega
  simp only [ofBytesLE?, hcond, ite_true]
  congr 1
  rw [toBytesLE, toWordListLE_flatMap_toBytesLE
      ofBytesLE_toBytesLE_UInt64 toBytesLE_length_UInt64 words.toList,
      KTokens.ofList_toList]

/-- Aligned bytes survive bytes → words → bytes roundtrip for `UInt16`. -/
theorem Words.toBytesLE_ofBytesLE?_some_UInt16 (bytes : List UInt8)
    (h : bytes.length % 2 = 0) :
    (ofBytesLE? (W := UInt16) bytes).map toBytesLE = some bytes := by
  have hbw : WordBytes.byteWidth UInt16 = 2 := rfl
  have h' : bytes.length % WordBytes.byteWidth UInt16 = 0 := by rw [hbw]; omega
  simp only [ofBytesLE?, h', ite_true, Option.map_some, toBytesLE, KTokens.toList_ofList]
  exact congrArg some
    (flatMap_toBytesLE_toWordListLE toBytesLE_length_UInt16 toBytesLE_ofBytesLE_UInt16 bytes h)

/-- Aligned bytes survive bytes → words → bytes roundtrip for `UInt32`. -/
theorem Words.toBytesLE_ofBytesLE?_some_UInt32 (bytes : List UInt8)
    (h : bytes.length % 4 = 0) :
    (ofBytesLE? (W := UInt32) bytes).map toBytesLE = some bytes := by
  have hbw : WordBytes.byteWidth UInt32 = 4 := rfl
  have h' : bytes.length % WordBytes.byteWidth UInt32 = 0 := by rw [hbw]; omega
  simp only [ofBytesLE?, h', ite_true, Option.map_some, toBytesLE, KTokens.toList_ofList]
  exact congrArg some
    (flatMap_toBytesLE_toWordListLE toBytesLE_length_UInt32 toBytesLE_ofBytesLE_UInt32 bytes h)

/-- Aligned bytes survive bytes → words → bytes roundtrip for `UInt64`. -/
theorem Words.toBytesLE_ofBytesLE?_some_UInt64 (bytes : List UInt8)
    (h : bytes.length % 8 = 0) :
    (ofBytesLE? (W := UInt64) bytes).map toBytesLE = some bytes := by
  have hbw : WordBytes.byteWidth UInt64 = 8 := rfl
  have h' : bytes.length % WordBytes.byteWidth UInt64 = 0 := by rw [hbw]; omega
  simp only [ofBytesLE?, h', ite_true, Option.map_some, toBytesLE, KTokens.toList_ofList]
  exact congrArg some
    (flatMap_toBytesLE_toWordListLE toBytesLE_length_UInt64 toBytesLE_ofBytesLE_UInt64 bytes h)

/-- `ofBytesLE?` returns `none` for non-aligned byte lists. -/
theorem Words.ofBytesLE?_none {W : Type} [WordBytes W] (bytes : List UInt8)
    (h : bytes.length % WordBytes.byteWidth W ≠ 0) :
    ofBytesLE? (W := W) bytes = none := by
  simp [ofBytesLE?, h]

/-! ## Indexing commutes with byte conversion

The word at index `i` in the parsed sequence equals the `i`-th element of the word list
obtained by `toWordListLE`. Combined with `toWordListLE_cons` from
`Silmaril.Proofs.Prelude.Words.Basic`, this gives the full chunk-indexing characterization:
element `i` equals `ofBytesLE (bytes.drop (i * byteWidth) |>.take byteWidth)`.
-/

/-- `get?` on a checked byte-parsed sequence is the `i`-th element of the word list. -/
theorem Words.get?_ofBytesLE?_eq {W : Type} [WordBytes W] (bytes : List UInt8)
    (h : bytes.length % WordBytes.byteWidth W = 0) (i : Nat) :
    ((ofBytesLE? bytes : Option (KTokens W)).bind (·.get? i)) =
      (toWordListLE bytes : List W)[i]? := by
  simp [ofBytesLE?, h, KTokens.get?_eq, KTokens.toList_ofList]

end Silmaril
