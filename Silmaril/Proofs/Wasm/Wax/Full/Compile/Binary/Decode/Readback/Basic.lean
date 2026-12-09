module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Sections

public section

/-! # Readback: combinators and primitives -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

open Silmaril.Wasm.Wax.Full.Binary.Decode
open Silmaril.Wasm.Wax.Full.Binary (Enc Out uleb sleb)

/-! ## Reads -/

theorem reads_pure {α : Type} (a : α) : Reads (pure a : Dec α) [] a := by
  intro c rest _ _
  simp [StateT.run, pure, StateT.pure, Except.pure]

theorem reads_bind {α β : Type} {d : Dec α} {f : α → Dec β} {b₁ b₂ : List UInt8} {a : α} {r : β}
    (h₁ : Reads d b₁ a) (h₂ : Reads (f a) b₂ r) : Reads (d >>= f) (b₁ ++ b₂) r := by
  intro c rest hp hc
  have e₁ := h₁ c (b₂ ++ rest) hp (by rw [hc, List.append_assoc])
  have hc₂ : ({ c with pos := c.pos + b₁.length } : Cursor).rest = b₂ ++ rest := by
    simp only [Cursor.rest] at hc ⊢
    rw [← List.drop_drop, hc, List.append_assoc, List.drop_left]
  have hp₂ : c.pos + b₁.length ≤ c.bytes.size := by
    have := congrArg List.length hc
    simp [Cursor.rest] at this; simp at hp ⊢; omega
  have e₂ := h₂ _ rest hp₂ hc₂
  simp only [StateT.run, bind, StateT.bind, Except.bind] at e₁ e₂ ⊢
  rw [e₁]; simp only; rw [e₂]
  simp [Nat.add_assoc]

theorem reads_get_pos {c : Cursor} : (pos : Dec Nat).run c = .ok (c.pos, c) := rfl

theorem reads_cons_eq {c : Cursor} {b : UInt8} {rest : List UInt8} (h : c.rest = b :: rest) :
    ∃ hp : c.pos < c.bytes.size, c.bytes[c.pos] = b := by
  simp only [Cursor.rest] at h
  have hl : c.pos < c.bytes.data.toList.length := by
    by_contra hn
    rw [List.drop_eq_nil_of_le (by omega)] at h
    cases h
  refine ⟨by simpa using hl, ?_⟩
  rw [List.drop_eq_getElem_cons hl] at h
  simp only [List.cons.injEq] at h
  rw [← h.1]; simp [ByteArray.getElem_eq_getElem_data]

theorem reads_readByte (w : String) (b : UInt8) : Reads (readByte w) [b] b.toNat := by
  intro c rest _ hc
  obtain ⟨hp, hb⟩ := reads_cons_eq (by simpa using hc)
  simp [readByte, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    set, StateT.set, pure, StateT.pure, Except.bind, Except.pure, hp, hb]

theorem reads_pos_bind {α : Type} {f : Nat → Dec α} {bs : List UInt8} {a : α}
    (h : ∀ p, Reads (f p) bs a) : Reads (pos >>= f) bs a := by
  intro c rest hp hc
  have := h c.pos c rest hp hc
  simpa [StateT.run, bind, StateT.bind, pos, get, getThe, MonadStateOf.get, StateT.get,
    Except.bind, pure, StateT.pure, Except.pure] using this

theorem reads_congr {α : Type} {d : Dec α} {bs bs' : List UInt8} {a : α}
    (h : Reads d bs a) (e : bs = bs') : Reads d bs' a := e ▸ h

theorem reads_ite_true {α : Type} {p : Prop} [Decidable p] {d e : Dec α} {bs : List UInt8} {a : α}
    (hp : p) (h : Reads d bs a) : Reads (if p then d else e) bs a := by
  simp only [hp, ↓reduceIte]; exact h

theorem reads_ite_false {α : Type} {p : Prop} [Decidable p] {d e : Dec α} {bs : List UInt8} {a : α}
    (hp : ¬ p) (h : Reads e bs a) : Reads (if p then d else e) bs a := by
  simp only [hp, ↓reduceIte]; exact h

theorem toNat_small {n : Nat} (h : n < 256) : n.toUInt8.toNat = n := by
  rw [Nat.toUInt8, UInt8.toNat_ofNat']; omega

theorem uleb_small {n : Nat} (h : n < 128) : uleb n = [n.toUInt8] := by
  rw [Silmaril.Wasm.Wax.Full.Binary.uleb]; simp [h]

theorem uleb_big {n : Nat} (h : ¬ n < 128) :
    uleb n = (128 + n % 128).toUInt8 :: uleb (n / 128) := by
  rw [Silmaril.Wasm.Wax.Full.Binary.uleb]; simp [h]

theorem mod_div_shift (n p : Nat) : n % 128 * p + n / 128 * (p * 128) = n * p := by
  have := Nat.mod_add_div n 128
  calc n % 128 * p + n / 128 * (p * 128) = (n % 128 + 128 * (n / 128)) * p := by
        rw [Nat.add_mul, Nat.mul_comm 128 (n / 128), Nat.mul_assoc, Nat.mul_comm 128 p]
    _ = n * p := by rw [this]

/-- The loop of `readU` reads the writer's `uleb n`. -/
theorem reads_readU_go (N : Nat) (w : String) (start : Nat) :
    ∀ (n shift k : Nat), (uleb n).length ≤ k →
      Reads (readU.go N w start shift k) (uleb n) (n * 2 ^ shift) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro shift k hk
    by_cases hn : n < 128
    · rw [uleb_small hn] at hk ⊢
      cases k with
      | zero => simp at hk
      | succ k =>
        simp only [readU.go]
        have := reads_bind (reads_readByte w n.toUInt8)
          (f := fun b => if b < 128 then pure (b % 128 * 2 ^ shift)
            else (do let r ← readU.go N w start (shift + 7) k; return b % 128 * 2 ^ shift + r))
          (reads_ite_true (by rw [toNat_small (by omega)]; exact hn) (reads_pure _))
        rw [toNat_small (by omega), Nat.mod_eq_of_lt hn] at this
        simpa using this
    · rw [uleb_big hn] at hk ⊢
      cases k with
      | zero => simp at hk
      | succ k =>
        simp only [readU.go]
        have hb : (128 + n % 128).toUInt8.toNat = 128 + n % 128 := toNat_small (by omega)
        have := reads_bind (reads_readByte w (128 + n % 128).toUInt8)
          (f := fun b => if b < 128 then pure (b % 128 * 2 ^ shift)
            else (do let r ← readU.go N w start (shift + 7) k; return b % 128 * 2 ^ shift + r))
          (reads_ite_false (by rw [hb]; omega)
            (reads_bind (ih (n / 128) (by omega) (shift + 7) k (by simpa using hk))
              (reads_pure (((128 + n % 128).toUInt8.toNat % 128 * 2 ^ shift) +
                n / 128 * 2 ^ (shift + 7)))))
        have key : n % 128 * 2 ^ shift + n / 128 * 2 ^ (shift + 7) = n * 2 ^ shift := by
          rw [show 2 ^ (shift + 7) = 2 ^ shift * 128 by rw [Nat.pow_add]]
          exact mod_div_shift n _
        rw [hb, show (128 + n % 128) % 128 = n % 128 by omega, key] at this
        simpa using this

theorem reads_readU (N : Nat) (w : String) {n : Nat} (hn : n < 2 ^ N)
    (hk : (uleb n).length ≤ (N + 6) / 7) : Reads (readU N w) (uleb n) n := by
  unfold readU
  refine reads_pos_bind fun start => ?_
  have := reads_bind (reads_readU_go N w start n 0 _ hk)
    (f := fun n => if n < 2 ^ N then pure n else failAt start (.lebOutOfRange N))
    (reads_ite_true (by simpa using hn) (reads_pure _))
  simpa using this

theorem sleb_small {i : Int} (h : -64 ≤ i ∧ i < 64) : sleb i = [(i % 128).toNat.toUInt8] := by
  rw [Silmaril.Wasm.Wax.Full.Binary.sleb]; simp [h]

theorem sleb_big {i : Int} (h : ¬ (-64 ≤ i ∧ i < 64)) :
    sleb i = (128 + (i % 128).toNat).toUInt8 :: sleb (i / 128) := by
  rw [Silmaril.Wasm.Wax.Full.Binary.sleb]; simp only [h, ↓reduceIte]

/-- The loop of `readU` reads the writer's `sleb i` for `i ≥ 0` (upstream writes some
indices with its signed writer). -/
theorem reads_readU_go_sleb (N : Nat) (w : String) (start : Nat) :
    ∀ (m : Nat) (i : Int), i.toNat = m → 0 ≤ i → ∀ (shift k : Nat), (sleb i).length ≤ k →
      Reads (readU.go N w start shift k) (sleb i) (m * 2 ^ shift) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro i hm hi shift k hk
    by_cases hs : -64 ≤ i ∧ i < 64
    · rw [sleb_small hs] at hk ⊢
      cases k with
      | zero => simp at hk
      | succ k =>
        simp only [readU.go]
        have hb : ((i % 128).toNat.toUInt8).toNat = m := by
          rw [toNat_small (by omega)]; omega
        have := reads_bind (reads_readByte w (i % 128).toNat.toUInt8)
          (f := fun b => if b < 128 then pure (b % 128 * 2 ^ shift)
            else (do let r ← readU.go N w start (shift + 7) k; return b % 128 * 2 ^ shift + r))
          (reads_ite_true (by rw [hb]; omega) (reads_pure _))
        rw [hb, Nat.mod_eq_of_lt (by omega)] at this
        simpa using this
    · rw [sleb_big hs] at hk ⊢
      cases k with
      | zero => simp at hk
      | succ k =>
        simp only [readU.go]
        have hb : (128 + (i % 128).toNat).toUInt8.toNat = 128 + m % 128 := by
          rw [toNat_small (by omega)]; omega
        have hd : (i / 128).toNat = m / 128 := by omega
        have := reads_bind (reads_readByte w (128 + (i % 128).toNat).toUInt8)
          (f := fun b => if b < 128 then pure (b % 128 * 2 ^ shift)
            else (do let r ← readU.go N w start (shift + 7) k; return b % 128 * 2 ^ shift + r))
          (reads_ite_false (by rw [hb]; omega)
            (reads_bind (ih (m / 128) (by omega) (i / 128) hd (by omega) (shift + 7) k
                (by simpa using hk))
              (reads_pure (((128 + (i % 128).toNat).toUInt8.toNat % 128 * 2 ^ shift) +
                m / 128 * 2 ^ (shift + 7)))))
        have key : m % 128 * 2 ^ shift + m / 128 * 2 ^ (shift + 7) = m * 2 ^ shift := by
          rw [show 2 ^ (shift + 7) = 2 ^ shift * 128 by rw [Nat.pow_add]]
          exact mod_div_shift m _
        rw [hb, show (128 + m % 128) % 128 = m % 128 by omega, key] at this
        simpa using this

theorem reads_readU_sleb (N : Nat) (w : String) {i : Int} (hi : 0 ≤ i) (hn : i.toNat < 2 ^ N)
    (hk : (sleb i).length ≤ (N + 6) / 7) : Reads (readU N w) (sleb i) i.toNat := by
  unfold readU
  refine reads_pos_bind fun start => ?_
  have := reads_bind (reads_readU_go_sleb N w start i.toNat i rfl hi 0 _ hk)
    (f := fun n => if n < 2 ^ N then pure n else failAt start (.lebOutOfRange N))
    (reads_ite_true (by simpa using hn) (reads_pure _))
  simpa using this

/-- The loop of `readS` reads the writer's `sleb i`. -/
theorem reads_readS_go (N : Nat) (w : String) (start : Nat) :
    ∀ (m : Nat) (i : Int), i.natAbs = m → ∀ (shift k : Nat) (acc : Int), (sleb i).length ≤ k →
      Reads (readS.go N w start shift k acc) (sleb i) (acc + i * 2 ^ shift) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro i hm shift k acc hk
    by_cases hs : -64 ≤ i ∧ i < 64
    · rw [sleb_small hs] at hk ⊢
      cases k with
      | zero => simp at hk
      | succ k =>
        simp only [readS.go]
        have hb : ((i % 128).toNat.toUInt8).toNat = (i % 128).toNat := toNat_small (by omega)
        by_cases hneg : i < 0
        · have := reads_bind (reads_readByte w (i % 128).toNat.toUInt8)
            (f := fun b => let acc := acc + ((b % 128 : Nat) : Int) * 2 ^ shift
              if b < 128 then (if b ≥ 64 then pure (acc - 2 ^ (shift + 7)) else pure acc)
              else readS.go N w start (shift + 7) k acc)
            (reads_ite_true (by rw [hb]; omega) (reads_ite_true (by rw [hb]; omega)
              (reads_pure _)))
          have e : acc + (((i % 128).toNat % 128 : Nat) : Int) * 2 ^ shift - 2 ^ (shift + 7) =
              acc + i * 2 ^ shift := by
            rw [Int.pow_add, Nat.mod_eq_of_lt (by omega)]
            have : ((i % 128).toNat : Int) = i + 128 := by omega
            rw [this]; grind
          rw [hb, e] at this
          simpa using this
        · have := reads_bind (reads_readByte w (i % 128).toNat.toUInt8)
            (f := fun b => let acc := acc + ((b % 128 : Nat) : Int) * 2 ^ shift
              if b < 128 then (if b ≥ 64 then pure (acc - 2 ^ (shift + 7)) else pure acc)
              else readS.go N w start (shift + 7) k acc)
            (reads_ite_true (by rw [hb]; omega) (reads_ite_false (by rw [hb]; omega)
              (reads_pure _)))
          have e : acc + (((i % 128).toNat % 128 : Nat) : Int) * 2 ^ shift = acc + i * 2 ^ shift := by
            rw [Nat.mod_eq_of_lt (by omega)]
            have : ((i % 128).toNat : Int) = i := by omega
            rw [this]
          rw [hb, e] at this
          simpa using this
    · rw [sleb_big hs] at hk ⊢
      cases k with
      | zero => simp at hk
      | succ k =>
        simp only [readS.go]
        have hb : (128 + (i % 128).toNat).toUInt8.toNat = 128 + (i % 128).toNat :=
          toNat_small (by omega)
        have := reads_bind (reads_readByte w (128 + (i % 128).toNat).toUInt8)
          (f := fun b => let acc := acc + ((b % 128 : Nat) : Int) * 2 ^ shift
            if b < 128 then (if b ≥ 64 then pure (acc - 2 ^ (shift + 7)) else pure acc)
            else readS.go N w start (shift + 7) k acc)
          (reads_ite_false (by rw [hb]; omega)
            (ih (i / 128).natAbs (by omega) (i / 128) rfl (shift + 7) k _ (by simpa using hk)))
        have e : acc + (((128 + (i % 128).toNat) % 128 : Nat) : Int) * 2 ^ shift +
            i / 128 * 2 ^ (shift + 7) = acc + i * 2 ^ shift := by
          rw [show (128 + (i % 128).toNat) % 128 = (i % 128).toNat by omega, Int.pow_add]
          have : ((i % 128).toNat : Int) = i % 128 := by omega
          rw [this]
          have h2 : i % 128 + 128 * (i / 128) = i := by omega
          simp only [Int.reducePow]
          calc acc + i % 128 * 2 ^ shift + i / 128 * (2 ^ shift * 128)
              = acc + (i % 128 + 128 * (i / 128)) * 2 ^ shift := by grind
            _ = acc + i * 2 ^ shift := by rw [h2]
        rw [hb, e] at this
        simpa using this

theorem reads_readS (N : Nat) (w : String) {i : Int} (h₁ : -(2 ^ (N - 1) : Int) ≤ i)
    (h₂ : i < 2 ^ (N - 1)) (hk : (sleb i).length ≤ (N + 6) / 7) : Reads (readS N w) (sleb i) i := by
  unfold readS
  refine reads_pos_bind fun start => ?_
  have := reads_bind (reads_readS_go N w start i.natAbs i rfl 0 _ 0 hk)
    (f := fun i => if -(2 ^ (N - 1) : Int) ≤ i ∧ i < 2 ^ (N - 1) then pure i
      else failAt start (.lebOutOfRange N))
    (reads_ite_true (by simp; omega) (reads_pure _))
  simpa using this

theorem sleb_length_le (k : Nat) (i : Int) (hk : 0 < k) (h₁ : -(2 ^ (7 * k - 1) : Int) ≤ i)
    (h₂ : i < 2 ^ (7 * k - 1)) : (sleb i).length ≤ k := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    by_cases hs : -64 ≤ i ∧ i < 64
    · rw [sleb_small hs]; simp
    · rw [sleb_big hs, List.length_cons]
      have hk0 : k ≠ 0 := by
        rintro rfl
        simp at h₁ h₂; omega
      have hp : (2 : Int) ^ (7 * (k + 1) - 1) = 2 ^ (7 * k - 1) * 128 := by
        rw [show 7 * (k + 1) - 1 = (7 * k - 1) + 7 by omega, Int.pow_add]; rfl
      rw [hp] at h₁ h₂
      have := ih (i / 128) (by omega) (by omega) (by omega)
      omega

/-! ## Byte strings -/

theorem reads_readBytes (w : String) (bs : List UInt8) :
    Reads (readBytes bs.length w) bs ⟨bs.toArray⟩ := by
  intro c rest hp hc
  simp only [Cursor.rest] at hc
  have hl : c.pos + bs.length ≤ c.bytes.size := by
    have := congrArg List.length hc
    simp at this; simp; omega
  have he : c.bytes.extract c.pos (c.pos + bs.length) = ⟨bs.toArray⟩ := by
    apply ByteArray.ext
    simp only [ByteArray.data_extract]
    apply Array.ext'
    simp only [Array.toList_extract, List.extract_eq_take_drop, Nat.add_sub_cancel_left]
    rw [hc, List.take_left]
  simp [readBytes, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    set, StateT.set, pure, StateT.pure, Except.bind, Except.pure, hl, he]

/-! ## Emits -/

open Silmaril.Wasm.Wax.Full.Binary (bytes byte sN u32? u64? sN?)

theorem emits_pure : Emits (pure () : Enc Unit) [] := by
  intro s; simp [StateT.run, pure, StateT.pure, Except.pure]

theorem emits_bind {e₁ : Enc Unit} {f : Unit → Enc Unit} {b₁ b₂ : List UInt8}
    (h₁ : Emits e₁ b₁) (h₂ : Emits (f ()) b₂) : Emits (e₁ >>= f) (b₁ ++ b₂) := by
  intro s
  have e₁' := h₁ s
  have e₂' := h₂ { s with bytes := s.bytes ++ b₁.toArray }
  simp only [StateT.run, bind, StateT.bind, Except.bind] at e₁' e₂' ⊢
  rw [e₁']; simp only; rw [e₂']; simp [Array.append_assoc]

theorem emits_bytes (l : List UInt8) : Emits (bytes l) l := by
  intro s
  simp [bytes, StateT.run, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    pure, Except.pure]

theorem emits_byte (n : Nat) : Emits (byte n) [n.toUInt8] := emits_bytes _

theorem emits_u32 {n : Nat} (w : String) (h : n < 2 ^ 32) :
    Emits (_root_.Silmaril.Wasm.Wax.Full.Binary.u32 n w) (uleb n) := by
  simp only [_root_.Silmaril.Wasm.Wax.Full.Binary.u32, u32?, h, ↓reduceIte]; exact emits_bytes _

theorem emits_u64 {n : Nat} (w : String) (h : n < 2 ^ 64) :
    Emits (_root_.Silmaril.Wasm.Wax.Full.Binary.u64 n w) (uleb n) := by
  simp only [_root_.Silmaril.Wasm.Wax.Full.Binary.u64, u64?, h, ↓reduceIte]; exact emits_bytes _

theorem emits_sN {bits : Nat} {i : Int} (w : String) (h₁ : -(2 ^ (bits - 1) : Int) ≤ i)
    (h₂ : i < 2 ^ (bits - 1)) : Emits (sN bits i w) (sleb i) := by
  simp only [sN, sN?, h₁, h₂, and_self, ↓reduceIte]; exact emits_bytes _

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode
