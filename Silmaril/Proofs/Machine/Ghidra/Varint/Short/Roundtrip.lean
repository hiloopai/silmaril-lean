module

public import Silmaril.Machine.Ghidra.Varint.Short.Defs
import Silmaril.Proofs.Machine.Ghidra.Varint.Short.Writes

/-! Existence from backing and initialized input bytes. The two-byte proof
uses the store order to show that writing the leading digit leaves the low
digit readable. The result store is observed in the trace and byte array. -/

namespace Silmaril.Machine.Ghidra.Varint.Short.Proofs

open Codec

private theorem short_of_one (s : State) (l : Layout) (a : UInt8)
    (ha : byteAt? s l.buffer = some a) (ha' : a.toNat < 128) : shortInput s l := by
  intro c d hc _
  rw [ha] at hc
  exact .inl (Option.some.inj hc ▸ ha')

private theorem short_of_two (s : State) (l : Layout) (b : UInt8)
    (hb : byteAt? s (l.buffer + 1) = some b) (hb' : b.toNat < 128) : shortInput s l := by
  intro c d _ hd
  rw [hb] at hd
  exact .inr (Option.some.inj hd ▸ hb')

public theorem get_one (s : State) (l : Layout) (a : UInt8)
    (hl : l.valid) (hr : backed s l.result 8)
    (ha : byteAt? s l.buffer = some a) (ha' : a.toNat < 128) :
    shortInput s l ∧ ∃ u, getSpec s l = .ok (1, u) ∧
      u.events.back? = some ⟨.store, .result, l.result, 8, a.toNat⟩ ∧
      ∀ i, i < 8 → byteAt? u (l.result + i) = some (a.toNat / 256^i).toUInt8 := by
  let r := read s l.buffer a.toNat
  have loadA := load_byte l s l.buffer a (by omega) ha
  have storeA := store_result l r a.toNat hl hr (by omega)
  refine ⟨short_of_one _ _ _ ha ha', written r .result l.result 8 a.toNat, ?_,
    Array.back?_push, byteAt_written _ _ _ _ _ hr⟩
  simp [getSpec, hl, loadA, Except.bind, bind, ha', storeA, r]
  rfl

public theorem get_two (s : State) (l : Layout) (a b : UInt8)
    (hl : l.valid) (hr : backed s l.result 8)
    (ha : byteAt? s l.buffer = some a) (ha' : 128 ≤ a.toNat)
    (hb : byteAt? s (l.buffer + 1) = some b) (hb' : b.toNat < 128) :
    let v := (a.toNat - 128) * 128 + b.toNat
    shortInput s l ∧ ∃ u, getSpec s l = .ok (2, u) ∧
      u.events.back? = some ⟨.store, .result, l.result, 8, v⟩ ∧
      ∀ i, i < 8 → byteAt? u (l.result + i) = some (v / 256^i).toUInt8 := by
  let v := (a.toNat - 128) * 128 + b.toNat
  let r := read s l.buffer a.toNat
  let t := read r (l.buffer + 1) b.toNat
  have loadA := load_byte l s l.buffer a (by omega) ha
  have loadB := load_byte l r (l.buffer + 1) b (by omega) hb
  have storeV := store_result l t v hl hr (by have := a.toNat_lt; omega)
  refine ⟨short_of_two _ _ _ hb hb', written t .result l.result 8 v, ?_,
    Array.back?_push, byteAt_written _ _ _ _ _ hr⟩
  simp [getSpec, hl, loadA, loadB, Except.bind, bind, Nat.not_lt_of_ge ha', storeV, r, t, v]
  rfl

private theorem byteAt_written_one (s : State) (p v : Nat) (hb : backed s p 1) :
    byteAt? (written s .buffer p 1 v) p = some v.toUInt8 := by
  simpa using byteAt_written s .buffer p 1 v hb 0 (by decide)

private theorem put_bytes (x : UInt64) (s : State) (l : Layout)
    (hx : x.toNat < 16384) (hl : l.valid) (hb : backed s l.buffer (width x).toNat) :
    ∃ t, putSpec x s l = .ok (width x, t) ∧ shortInput t l ∧
      (backed s l.result 8 → backed t l.result 8) ∧
      if x.toNat < 128 then byteAt? t l.buffer = some x.toNat.toUInt8 else
        byteAt? t l.buffer = some (128 + x.toNat / 128).toUInt8 ∧
        byteAt? t (l.buffer + 1) = some (x.toNat % 128).toUInt8 := by
  by_cases h : x.toNat < 128
  · simp only [width, ite_eq_left h] at hb ⊢
    let t := written s .buffer l.buffer 1 x.toNat
    have wr := store_byte l s l.buffer x.toNat hb (by omega) (by omega)
    have rd := byteAt_written_one s l.buffer x.toNat hb
    refine ⟨t, ?_, short_of_one _ _ _ rd (by simp; omega), by simp [t], rd⟩
    simp [putSpec, h, hl, wr]
    rfl
  · simp only [width, ite_eq_right h] at hb ⊢
    change backed s l.buffer 2 at hb
    let hi := 128 + x.toNat / 128
    let lo := x.toNat % 128
    let r := written s .buffer (l.buffer + 1) 1 lo
    let t := written r .buffer l.buffer 1 hi
    have hb1 : backed s (l.buffer + 1) 1 := by unfold backed at *; omega
    have hb0 : backed r l.buffer 1 := by simp [r]; unfold backed at *; omega
    have wr1 := store_byte l s (l.buffer + 1) lo hb1 (by omega) (by omega)
    have wr0 := store_byte l r l.buffer hi hb0 (by omega) (by omega)
    have rd0 := byteAt_written_one r l.buffer hi hb0
    have rd1 : byteAt? t (l.buffer + 1) = some lo.toUInt8 :=
      (next_written r l.buffer hi hb0).trans (byteAt_written_one s (l.buffer + 1) lo hb1)
    refine ⟨t, ?_, short_of_two _ _ _ rd1 (by simp; omega), by simp [t, r], rd0, rd1⟩
    simp [putSpec, h, hl, wr0, wr1, bind, Except.bind, r, hi, lo]
    rfl

public theorem put_ok (x : UInt64) (s : State) (l : Layout)
    (hx : x.toNat < 16384) (hl : l.valid) (hb : backed s l.buffer (width x).toNat) :
    ∃ t, putSpec x s l = .ok (width x, t) ∧ shortInput t l := by
  obtain ⟨t, hp, hs, _⟩ := put_bytes x s l hx hl hb
  exact ⟨t, hp, hs⟩

public theorem roundtrip (x : UInt64) (s : State) (l : Layout)
    (hx : x.toNat < 16384) (hl : l.valid)
    (hb : backed s l.buffer (width x).toNat) (hr : backed s l.result 8) :
    ∃ t u, putSpec x s l = .ok (width x, t) ∧ shortInput t l ∧
      getSpec t l = .ok (width x, u) ∧
      u.events.back? = some ⟨.store, .result, l.result, 8, x.toNat⟩ ∧
      ∀ i, i < 8 → byteAt? u (l.result + i) = some (x.toNat / 256^i).toUInt8 := by
  obtain ⟨t, hp, hs, hrt, enc⟩ := put_bytes x s l hx hl hb
  split at enc
  next h =>
    have a : x.toNat.toUInt8.toNat = x.toNat := by simp; omega
    obtain ⟨_, u, hu⟩ := get_one t l _ hl (hrt hr) enc (by rw [a]; exact h)
    exact ⟨t, u, hp, hs, by simpa only [a, width, ite_eq_left h] using hu⟩
  next h =>
    have a : (128 + x.toNat / 128).toUInt8.toNat = 128 + x.toNat / 128 := by simp; omega
    have b : (x.toNat % 128).toUInt8.toNat = x.toNat % 128 := by simp; omega
    have v : (128 + x.toNat / 128 - 128) * 128 + x.toNat % 128 = x.toNat := by omega
    obtain ⟨_, u, hu⟩ := get_two t l _ _ hl (hrt hr)
      enc.1 (by rw [a]; omega) enc.2 (by rw [b]; omega)
    exact ⟨t, u, hp, hs, by simpa only [a, b, v, width, ite_eq_right h] using hu⟩

end Silmaril.Machine.Ghidra.Varint.Short.Proofs
