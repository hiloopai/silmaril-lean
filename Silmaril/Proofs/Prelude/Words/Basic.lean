module

public import Silmaril.Prelude.Words.Defs
import Mathlib.Data.UInt
import Mathlib.Tactic
import Init.Data.List.Lemmas

/-! Raw proofs backing `Silmaril.Prelude.Words.Thms`.

All public declarations here are accessed via the `Silmaril.Prelude.Words.Thms` header.
-/

public section
namespace Silmaril.Proofs.Prelude.Words

open Silmaril.Words

/-! ## Helper lemmas for UInt types (follow the Crypto.Word pattern) -/

private theorem uint8_lt_256 (b : UInt8) : b.toNat < 256 := by
  have h := b.toBitVec.isLt; simpa using h

private theorem uint16_lt_256p2 (w : UInt16) : w.toNat < 256 ^ 2 := by
  have : 256 ^ 2 = 2 ^ 16 := by norm_num
  have h := w.toBitVec.isLt; simpa [this] using h

private theorem uint32_lt_256p4 (w : UInt32) : w.toNat < 256 ^ 4 := by
  have : 256 ^ 4 = 2 ^ 32 := by norm_num
  have h := w.toBitVec.isLt; simpa [this] using h

private theorem uint64_lt_256p8 (w : UInt64) : w.toNat < 256 ^ 8 := by
  have : 256 ^ 8 = 2 ^ 64 := by norm_num
  have h := w.toBitVec.isLt; simpa [this] using h

private theorem uint8_eq_of_toNat_eq {x y : UInt8} (h : x.toNat = y.toNat) : x = y := by
  calc x = UInt8.ofNat x.toNat := by symm; exact UInt8.ofNat_toNat
       _ = UInt8.ofNat y.toNat := by rw [h]
       _ = y := UInt8.ofNat_toNat

private theorem uint16_eq_of_toNat_eq {x y : UInt16} (h : x.toNat = y.toNat) : x = y := by
  calc x = UInt16.ofNat x.toNat := by symm; exact UInt16.ofNat_toNat
       _ = UInt16.ofNat y.toNat := by rw [h]
       _ = y := UInt16.ofNat_toNat

private theorem uint32_eq_of_toNat_eq {x y : UInt32} (h : x.toNat = y.toNat) : x = y := by
  calc x = UInt32.ofNat x.toNat := by symm; exact UInt32.ofNat_toNat
       _ = UInt32.ofNat y.toNat := by rw [h]
       _ = y := UInt32.ofNat_toNat

private theorem uint64_eq_of_toNat_eq {x y : UInt64} (h : x.toNat = y.toNat) : x = y := by
  calc x = UInt64.ofNat x.toNat := by symm; exact UInt64.ofNat_toNat
       _ = UInt64.ofNat y.toNat := by rw [h]
       _ = y := UInt64.ofNat_toNat

/-! ## 16-bit roundtrip proofs -/

set_option maxHeartbeats 400000 in
theorem ofBytesLE16_toBytesLE16 (w : UInt16) :
    ofBytesLE16 (toBytesLE16 w).1 (toBytesLE16 w).2 = w := by
  apply uint16_eq_of_toNat_eq
  dsimp [toBytesLE16, ofBytesLE16]
  simp [UInt16.toNat_ofNat]
  have hx := uint16_lt_256p2 w; omega

set_option maxHeartbeats 400000 in
theorem toBytesLE16_ofBytesLE16 (b0 b1 : UInt8) :
    toBytesLE16 (ofBytesLE16 b0 b1) = (b0, b1) := by
  have h0 := uint8_lt_256 b0; have h1 := uint8_lt_256 b1
  dsimp [toBytesLE16, ofBytesLE16]
  congr 1
  -- e_fst (LSB, b0): UInt8/16 constructors still present; simp reduces them
  · apply uint8_eq_of_toNat_eq; simp
  -- e_snd (MSB, b1): simp reduces constructors, omega handles the / 256 arithmetic
  · apply uint8_eq_of_toNat_eq; simp; omega

set_option maxHeartbeats 400000 in
theorem ofBytesBE16_toBytesBE16 (w : UInt16) :
    ofBytesBE16 (toBytesBE16 w).1 (toBytesBE16 w).2 = w := by
  apply uint16_eq_of_toNat_eq
  dsimp [toBytesBE16, ofBytesBE16]
  simp [UInt16.toNat_ofNat]
  have hx := uint16_lt_256p2 w; omega

set_option maxHeartbeats 400000 in
theorem toBytesBE16_ofBytesBE16 (b0 b1 : UInt8) :
    toBytesBE16 (ofBytesBE16 b0 b1) = (b0, b1) := by
  have h0 := uint8_lt_256 b0; have h1 := uint8_lt_256 b1
  dsimp [toBytesBE16, ofBytesBE16]
  congr 1
  -- e_fst (MSB, b0): simp reduces constructors, omega handles the / 256 arithmetic
  · apply uint8_eq_of_toNat_eq; simp; omega
  -- e_snd (LSB, b1): UInt8/16 constructors still present; simp reduces and closes
  · apply uint8_eq_of_toNat_eq; simp

/-! ## 32-bit roundtrip proofs -/

set_option maxHeartbeats 600000 in
theorem ofBytesLE32_toBytesLE32 (w : UInt32) :
    ofBytesLE32 (toBytesLE32 w).1 (toBytesLE32 w).2.1
      (toBytesLE32 w).2.2.1 (toBytesLE32 w).2.2.2 = w := by
  apply uint32_eq_of_toNat_eq
  dsimp [toBytesLE32, ofBytesLE32]
  simp [UInt32.toNat_ofNat]
  have hx := uint32_lt_256p4 w; omega

set_option maxHeartbeats 600000 in
theorem toBytesLE32_ofBytesLE32 (b0 b1 b2 b3 : UInt8) :
    toBytesLE32 (ofBytesLE32 b0 b1 b2 b3) = (b0, b1, b2, b3) := by
  have h0 := uint8_lt_256 b0; have h1 := uint8_lt_256 b1
  have h2 := uint8_lt_256 b2; have h3 := uint8_lt_256 b3
  dsimp [toBytesLE32, ofBytesLE32]
  simp [UInt32.toNat_ofNat]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply uint8_eq_of_toNat_eq; simp; omega)

set_option maxHeartbeats 600000 in
theorem ofBytesBE32_toBytesBE32 (w : UInt32) :
    ofBytesBE32 (toBytesBE32 w).1 (toBytesBE32 w).2.1
      (toBytesBE32 w).2.2.1 (toBytesBE32 w).2.2.2 = w := by
  apply uint32_eq_of_toNat_eq
  dsimp [toBytesBE32, ofBytesBE32]
  simp [UInt32.toNat_ofNat]
  have hx := uint32_lt_256p4 w; omega

set_option maxHeartbeats 600000 in
theorem toBytesBE32_ofBytesBE32 (b0 b1 b2 b3 : UInt8) :
    toBytesBE32 (ofBytesBE32 b0 b1 b2 b3) = (b0, b1, b2, b3) := by
  have h0 := uint8_lt_256 b0; have h1 := uint8_lt_256 b1
  have h2 := uint8_lt_256 b2; have h3 := uint8_lt_256 b3
  dsimp [toBytesBE32, ofBytesBE32]
  simp [UInt32.toNat_ofNat]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply uint8_eq_of_toNat_eq; simp; omega)

/-! ## 64-bit roundtrip proofs -/

set_option maxHeartbeats 1200000 in
theorem ofBytesLE64_toBytesLE64 (w : UInt64) :
    ofBytesLE64 (toBytesLE64 w).1 (toBytesLE64 w).2.1 (toBytesLE64 w).2.2.1
      (toBytesLE64 w).2.2.2.1 (toBytesLE64 w).2.2.2.2.1 (toBytesLE64 w).2.2.2.2.2.1
      (toBytesLE64 w).2.2.2.2.2.2.1 (toBytesLE64 w).2.2.2.2.2.2.2 = w := by
  apply uint64_eq_of_toNat_eq
  dsimp [toBytesLE64, ofBytesLE64]
  simp [UInt64.toNat_ofNat]
  have hx := uint64_lt_256p8 w; omega

set_option maxHeartbeats 1200000 in
theorem toBytesLE64_ofBytesLE64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    toBytesLE64 (ofBytesLE64 b0 b1 b2 b3 b4 b5 b6 b7) = (b0, b1, b2, b3, b4, b5, b6, b7) := by
  have h0 := uint8_lt_256 b0; have h1 := uint8_lt_256 b1
  have h2 := uint8_lt_256 b2; have h3 := uint8_lt_256 b3
  have h4 := uint8_lt_256 b4; have h5 := uint8_lt_256 b5
  have h6 := uint8_lt_256 b6; have h7 := uint8_lt_256 b7
  dsimp [toBytesLE64, ofBytesLE64]
  simp [UInt64.toNat_ofNat]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply uint8_eq_of_toNat_eq; simp; omega)

set_option maxHeartbeats 1200000 in
theorem ofBytesBE64_toBytesBE64 (w : UInt64) :
    ofBytesBE64 (toBytesBE64 w).1 (toBytesBE64 w).2.1 (toBytesBE64 w).2.2.1
      (toBytesBE64 w).2.2.2.1 (toBytesBE64 w).2.2.2.2.1 (toBytesBE64 w).2.2.2.2.2.1
      (toBytesBE64 w).2.2.2.2.2.2.1 (toBytesBE64 w).2.2.2.2.2.2.2 = w := by
  apply uint64_eq_of_toNat_eq
  dsimp [toBytesBE64, ofBytesBE64]
  simp [UInt64.toNat_ofNat]
  have hx := uint64_lt_256p8 w; omega

set_option maxHeartbeats 1200000 in
theorem toBytesBE64_ofBytesBE64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    toBytesBE64 (ofBytesBE64 b0 b1 b2 b3 b4 b5 b6 b7) = (b0, b1, b2, b3, b4, b5, b6, b7) := by
  have h0 := uint8_lt_256 b0; have h1 := uint8_lt_256 b1
  have h2 := uint8_lt_256 b2; have h3 := uint8_lt_256 b3
  have h4 := uint8_lt_256 b4; have h5 := uint8_lt_256 b5
  have h6 := uint8_lt_256 b6; have h7 := uint8_lt_256 b7
  dsimp [toBytesBE64, ofBytesBE64]
  simp [UInt64.toNat_ofNat]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply uint8_eq_of_toNat_eq; simp; omega)

/-! ## `WordBytes` instance roundtrip laws

Each proof uses definitional equality: the instance fields reduce to the
per-converter functions, whose roundtrips are proved above.
-/

/-- `toBytesLE w` for `UInt16` has length 2. -/
theorem toBytesLE_length_UInt16 (w : UInt16) :
    (WordBytes.toBytesLE (W := UInt16) w).length = 2 := rfl

/-- `toBytesLE w` for `UInt32` has length 4. -/
theorem toBytesLE_length_UInt32 (w : UInt32) :
    (WordBytes.toBytesLE (W := UInt32) w).length = 4 := rfl

/-- `toBytesLE w` for `UInt64` has length 8. -/
theorem toBytesLE_length_UInt64 (w : UInt64) :
    (WordBytes.toBytesLE (W := UInt64) w).length = 8 := rfl

/-- `toBytesBE w` for `UInt16` has length 2. -/
theorem toBytesBE_length_UInt16 (w : UInt16) :
    (WordBytes.toBytesBE (W := UInt16) w).length = 2 := rfl

/-- `toBytesBE w` for `UInt32` has length 4. -/
theorem toBytesBE_length_UInt32 (w : UInt32) :
    (WordBytes.toBytesBE (W := UInt32) w).length = 4 := rfl

/-- `toBytesBE w` for `UInt64` has length 8. -/
theorem toBytesBE_length_UInt64 (w : UInt64) :
    (WordBytes.toBytesBE (W := UInt64) w).length = 8 := rfl

/-! ### LE pack → unpack is identity -/

theorem ofBytesLE_toBytesLE_UInt16 (w : UInt16) :
    WordBytes.ofBytesLE (W := UInt16) (WordBytes.toBytesLE w) = w := by
  show ofBytesLE16 (toBytesLE16 w).1 (toBytesLE16 w).2 = w
  exact ofBytesLE16_toBytesLE16 w

theorem ofBytesLE_toBytesLE_UInt32 (w : UInt32) :
    WordBytes.ofBytesLE (W := UInt32) (WordBytes.toBytesLE w) = w := by
  show ofBytesLE32 (toBytesLE32 w).1 (toBytesLE32 w).2.1
         (toBytesLE32 w).2.2.1 (toBytesLE32 w).2.2.2 = w
  exact ofBytesLE32_toBytesLE32 w

theorem ofBytesLE_toBytesLE_UInt64 (w : UInt64) :
    WordBytes.ofBytesLE (W := UInt64) (WordBytes.toBytesLE w) = w := by
  show ofBytesLE64 (toBytesLE64 w).1 (toBytesLE64 w).2.1 (toBytesLE64 w).2.2.1
         (toBytesLE64 w).2.2.2.1 (toBytesLE64 w).2.2.2.2.1 (toBytesLE64 w).2.2.2.2.2.1
         (toBytesLE64 w).2.2.2.2.2.2.1 (toBytesLE64 w).2.2.2.2.2.2.2 = w
  exact ofBytesLE64_toBytesLE64 w

/-! ### LE unpack → pack recovers bytes -/

theorem toBytesLE_ofBytesLE_UInt16 (bs : List UInt8) (h : bs.length = 2) :
    WordBytes.toBytesLE (W := UInt16) (WordBytes.ofBytesLE bs) = bs := by
  obtain ⟨b0, b1, rfl⟩ : ∃ b0 b1, bs = [b0, b1] := by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨_, _⟩⟩⟩ <;> simp_all
  show (let (b0', b1') := toBytesLE16 (ofBytesLE16 b0 b1); [b0', b1']) = [b0, b1]
  rw [toBytesLE16_ofBytesLE16 b0 b1]

theorem toBytesLE_ofBytesLE_UInt32 (bs : List UInt8) (h : bs.length = 4) :
    WordBytes.toBytesLE (W := UInt32) (WordBytes.ofBytesLE bs) = bs := by
  obtain ⟨b0, b1, b2, b3, rfl⟩ : ∃ b0 b1 b2 b3, bs = [b0, b1, b2, b3] := by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp_all
  show (let (b0', b1', b2', b3') := toBytesLE32 (ofBytesLE32 b0 b1 b2 b3); [b0', b1', b2', b3']) =
    [b0, b1, b2, b3]
  rw [toBytesLE32_ofBytesLE32 b0 b1 b2 b3]

theorem toBytesLE_ofBytesLE_UInt64 (bs : List UInt8) (h : bs.length = 8) :
    WordBytes.toBytesLE (W := UInt64) (WordBytes.ofBytesLE bs) = bs := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ :
      ∃ b0 b1 b2 b3 b4 b5 b6 b7, bs = [b0, b1, b2, b3, b4, b5, b6, b7] := by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp_all
  show (let (b0', b1', b2', b3', b4', b5', b6', b7') :=
        toBytesLE64 (ofBytesLE64 b0 b1 b2 b3 b4 b5 b6 b7);
      [b0', b1', b2', b3', b4', b5', b6', b7']) = [b0, b1, b2, b3, b4, b5, b6, b7]
  rw [toBytesLE64_ofBytesLE64 b0 b1 b2 b3 b4 b5 b6 b7]

/-! ### BE pack → unpack is identity -/

theorem ofBytesBE_toBytesBE_UInt16 (w : UInt16) :
    WordBytes.ofBytesBE (W := UInt16) (WordBytes.toBytesBE w) = w := by
  show ofBytesBE16 (toBytesBE16 w).1 (toBytesBE16 w).2 = w
  exact ofBytesBE16_toBytesBE16 w

theorem ofBytesBE_toBytesBE_UInt32 (w : UInt32) :
    WordBytes.ofBytesBE (W := UInt32) (WordBytes.toBytesBE w) = w := by
  show ofBytesBE32 (toBytesBE32 w).1 (toBytesBE32 w).2.1
         (toBytesBE32 w).2.2.1 (toBytesBE32 w).2.2.2 = w
  exact ofBytesBE32_toBytesBE32 w

theorem ofBytesBE_toBytesBE_UInt64 (w : UInt64) :
    WordBytes.ofBytesBE (W := UInt64) (WordBytes.toBytesBE w) = w := by
  show ofBytesBE64 (toBytesBE64 w).1 (toBytesBE64 w).2.1 (toBytesBE64 w).2.2.1
         (toBytesBE64 w).2.2.2.1 (toBytesBE64 w).2.2.2.2.1 (toBytesBE64 w).2.2.2.2.2.1
         (toBytesBE64 w).2.2.2.2.2.2.1 (toBytesBE64 w).2.2.2.2.2.2.2 = w
  exact ofBytesBE64_toBytesBE64 w

/-! ### BE unpack → pack recovers bytes -/

theorem toBytesBE_ofBytesBE_UInt16 (bs : List UInt8) (h : bs.length = 2) :
    WordBytes.toBytesBE (W := UInt16) (WordBytes.ofBytesBE bs) = bs := by
  obtain ⟨b0, b1, rfl⟩ : ∃ b0 b1, bs = [b0, b1] := by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨_, _⟩⟩⟩ <;> simp_all
  show (let (b0', b1') := toBytesBE16 (ofBytesBE16 b0 b1); [b0', b1']) = [b0, b1]
  rw [toBytesBE16_ofBytesBE16 b0 b1]

theorem toBytesBE_ofBytesBE_UInt32 (bs : List UInt8) (h : bs.length = 4) :
    WordBytes.toBytesBE (W := UInt32) (WordBytes.ofBytesBE bs) = bs := by
  obtain ⟨b0, b1, b2, b3, rfl⟩ : ∃ b0 b1 b2 b3, bs = [b0, b1, b2, b3] := by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp_all
  show (let (b0', b1', b2', b3') := toBytesBE32 (ofBytesBE32 b0 b1 b2 b3); [b0', b1', b2', b3']) =
    [b0, b1, b2, b3]
  rw [toBytesBE32_ofBytesBE32 b0 b1 b2 b3]

theorem toBytesBE_ofBytesBE_UInt64 (bs : List UInt8) (h : bs.length = 8) :
    WordBytes.toBytesBE (W := UInt64) (WordBytes.ofBytesBE bs) = bs := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ :
      ∃ b0 b1 b2 b3 b4 b5 b6 b7, bs = [b0, b1, b2, b3, b4, b5, b6, b7] := by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp_all
  show (let (b0', b1', b2', b3', b4', b5', b6', b7') :=
        toBytesBE64 (ofBytesBE64 b0 b1 b2 b3 b4 b5 b6 b7);
      [b0', b1', b2', b3', b4', b5', b6', b7']) = [b0, b1, b2, b3, b4, b5, b6, b7]
  rw [toBytesBE64_ofBytesBE64 b0 b1 b2 b3 b4 b5 b6 b7]

/-! ## Structural list lemmas for `toWordListLE` -/

/-- `(front ++ rest).take front.length = front` by structural induction. -/
private theorem take_prefix_exact {α : Type} :
    ∀ (front rest : List α), (front ++ rest).take front.length = front
  | [], _ => rfl
  | h :: t, rest => congrArg (h :: ·) (take_prefix_exact t rest)

/-- `(front ++ rest).drop front.length = rest` by structural induction. -/
private theorem drop_prefix_exact {α : Type} :
    ∀ (front rest : List α), (front ++ rest).drop front.length = rest
  | [], _ => rfl
  | _ :: t, rest => drop_prefix_exact t rest

/-- `toWordListLE (front ++ rest) = ofBytesLE front :: toWordListLE rest`
when `front.length = byteWidth`. Key inductive step for roundtrip proofs. -/
theorem toWordListLE_cons {W : Type} [inst : WordBytes W] {front rest : List UInt8}
    (hlen : front.length = inst.byteWidth) :
    toWordListLE (front ++ rest) = inst.ofBytesLE front :: toWordListLE rest := by
  rcases front with _ | ⟨b, t⟩
  · simp only [List.length_nil] at hlen
    exact absurd inst.byteWidthPos (by omega)
  · have h1 : ((b :: t) ++ rest).take inst.byteWidth = (b :: t) := by
      rw [← hlen]; exact take_prefix_exact (b :: t) rest
    have h2 : ((b :: t) ++ rest).drop inst.byteWidth = rest := by
      rw [← hlen]; exact drop_prefix_exact (b :: t) rest
    -- toWordListLE uses well-founded recursion; normalize to cons form, then unfold
    rw [show (b :: t) ++ rest = b :: (t ++ rest) from rfl]
    simp only [toWordListLE]
    rw [show b :: (t ++ rest) = (b :: t) ++ rest from rfl, h1, h2]

/-- `toWordListLE (words.flatMap toBytesLE) = words` given roundtrip and length hypotheses. -/
theorem toWordListLE_flatMap_toBytesLE {W : Type} [inst : WordBytes W]
    (hrt : ∀ w : W, inst.ofBytesLE (inst.toBytesLE w) = w)
    (hlen : ∀ w : W, (inst.toBytesLE w).length = inst.byteWidth)
    (words : List W) :
    toWordListLE (words.flatMap inst.toBytesLE) = words := by
  induction words with
  | nil => simp [toWordListLE]
  | cons w ws ih =>
    simp only [List.flatMap_cons]
    rw [toWordListLE_cons (hlen w), hrt w, ih]

/-! ## Auxiliary induction for the reverse roundtrip
We prove the reverse roundtrip by induction on the number of words in the byte list. -/
private theorem flatMap_toWordListLE_aux {W : Type} [inst : WordBytes W]
    (_hlen_w : ∀ w : W, (inst.toBytesLE w).length = inst.byteWidth)
    (hrt2 : ∀ bs : List UInt8, bs.length = inst.byteWidth → inst.toBytesLE (inst.ofBytesLE bs) = bs) :
    ∀ n : Nat, ∀ bytes : List UInt8, bytes.length = n * inst.byteWidth →
      (toWordListLE bytes : List W).flatMap inst.toBytesLE = bytes := by
  intro n
  induction n with
  | zero =>
    intro bytes h
    simp only [Nat.zero_mul] at h
    have hbytes : bytes = [] := by cases bytes with
      | nil => rfl
      | cons _ _ => exact absurd h (by simp)
    simp [hbytes, toWordListLE]
  | succ k ih =>
    intro bytes h
    rcases bytes with _ | ⟨b, bs⟩
    · simp only [List.length_nil, Nat.succ_mul] at h
      exact absurd h (by have := inst.byteWidthPos; omega)
    · simp only [toWordListLE, List.flatMap_cons]
      have htake_len : ((b :: bs).take inst.byteWidth).length = inst.byteWidth := by
        rw [List.length_take]
        simp only [List.length_cons, Nat.succ_mul] at h ⊢
        have hpos := inst.byteWidthPos
        have hkbw := Nat.zero_le (k * inst.byteWidth)
        omega
      rw [hrt2 _ htake_len]
      have hdrop_len : ((b :: bs).drop inst.byteWidth).length = k * inst.byteWidth := by
        simp only [List.length_drop, List.length_cons, Nat.succ_mul] at *
        have hpos := inst.byteWidthPos
        have hkbw := Nat.zero_le (k * inst.byteWidth)
        omega
      rw [ih _ hdrop_len]
      exact List.take_append_drop inst.byteWidth (b :: bs)

/-- `(toWordListLE bytes).flatMap toBytesLE = bytes` when `bytes.length % byteWidth = 0`. -/
theorem flatMap_toBytesLE_toWordListLE {W : Type} [inst : WordBytes W]
    (hlen_w : ∀ w : W, (inst.toBytesLE w).length = inst.byteWidth)
    (hrt2 : ∀ bs : List UInt8, bs.length = inst.byteWidth → inst.toBytesLE (inst.ofBytesLE bs) = bs)
    (bytes : List UInt8) (h : bytes.length % inst.byteWidth = 0) :
    (toWordListLE bytes : List W).flatMap inst.toBytesLE = bytes :=
  flatMap_toWordListLE_aux hlen_w hrt2 (bytes.length / inst.byteWidth) bytes
    (by rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)])

end Silmaril.Proofs.Prelude.Words
