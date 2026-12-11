module

public import Silmaril.Machine.Ghidra.Varint.Short.Defs
public import Silmaril.Machine.Ghidra.Varint.Codec.Expected

/-! The consecutive updates in `Codec.store` are the same array edit as
the indexed map in `Codec.Expected.effect`. Backed reads and writes also
determine the payloads for the short roundtrip. -/

namespace Silmaril.Machine.Ghidra.Varint.Short.Proofs

open Codec

@[expose] public def writeLE (bytes : Array (Option UInt8)) (start n v : Nat) :=
  (List.range n).foldl (fun acc i =>
    acc.setIfInBounds (start + i) (some (v / 256^i).toUInt8)) bytes

private theorem writeLE_succ (bytes : Array (Option UInt8)) (start n v : Nat) :
    writeLE bytes start (n + 1) v =
      (writeLE bytes start n v).setIfInBounds (start + n) (some (v / 256^n).toUInt8) := by
  simp [writeLE, List.range_succ]

private theorem writeLE_spec (bytes : Array (Option UInt8)) (start n v : Nat) :
    writeLE bytes start n v = bytes.mapIdx fun i old =>
      if start ≤ i ∧ i < start + n then some (v / 256^(i - start)).toUInt8 else old := by
  induction n with
  | zero =>
    apply Array.ext (by simp [writeLE])
    intro i hi _
    simp [writeLE, show ¬ (start ≤ i ∧ i < start) by omega]
  | succ n ih =>
    rw [writeLE_succ, ih]
    apply Array.ext (by simp)
    intro i hi _
    by_cases h : start + n = i
    · subst i
      simp
    · rw [Array.getElem_setIfInBounds_ne (by simpa using hi) h]
      simp [show i < start + (n + 1) ↔ i < start + n by omega]

@[expose] public def written (s : State) (tag : Tag) (p n v : Nat) : State :=
  { s with bytes := writeLE s.bytes (p - s.base) n v,
           events := s.events.push ⟨.store, tag, p, n, v⟩ }

@[expose] public def read (s : State) (p v : Nat) : State :=
  { s with events := s.events.push ⟨.load, .buffer, p, 1, v⟩ }

@[simp] public theorem backed_written (s : State) (tag : Tag) (p n v q m : Nat) :
    backed (written s tag p n v) q m ↔ backed s q m := by
  simp [backed, written, writeLE_spec]

public theorem byteAt_written (s : State) (tag : Tag) (p n v : Nat)
    (hb : backed s p n) (i : Nat) (hi : i < n) :
    byteAt? (written s tag p n v) (p + i) = some (v / 256^i).toUInt8 := by
  unfold backed at hb
  simp only [byteAt?, written, ite_eq_left (show s.base ≤ p + i by omega),
    show p + i - s.base = p - s.base + i by omega]
  have bounds : p - s.base + i < s.bytes.size := by omega
  simp [writeLE_spec, bounds, hi]
  omega

public theorem next_written (s : State) (p v : Nat) (hb : backed s p 1) :
    byteAt? (written s .buffer p 1 v) (p + 1) = byteAt? s (p + 1) := by
  unfold backed at hb
  simp [byteAt?, written, writeLE, show p - s.base ≠ p + 1 - s.base by omega]

public theorem buffer_region (l : Layout) (s : State) (p : Nat) (k : Kind)
    (hb : backed s p 1) (hp : l.buffer ≤ p ∧ p < l.buffer + 9) :
    region l s k p 1 = .ok .buffer := by
  simp [region, hb.1, hb.2, hp.1, show p + 1 ≤ l.buffer + 9 by omega]
  rfl

public theorem store_byte (l : Layout) (s : State) (p v : Nat)
    (hb : backed s p 1) (hp : l.buffer ≤ p ∧ p < l.buffer + 9) (hv : v < 256) :
    store l s p 1 v = .ok (written s .buffer p 1 v) := by
  simp [store, buffer_region _ _ _ _ hb hp, Nat.mod_eq_of_lt hv, written, writeLE]
  rfl

public theorem store_result (l : Layout) (s : State) (v : Nat)
    (hl : l.valid) (hr : backed s l.result 8) (hv : v < 2^64) :
    store l s l.result 8 v = .ok (written s .result l.result 8 v) := by
  simp only [Layout.valid, disjoint, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at hl
  have outside : ¬ (l.buffer ≤ l.result ∧ l.result + 8 ≤ l.buffer + 9) := by omega
  have tag : region l s .store l.result 8 = .ok .result := by
    simp only [region, Bool.and_eq_true, decide_eq_true_eq, outside]
    simp [hr.1, hr.2]
    rfl
  simp [store, tag, Nat.mod_eq_of_lt (show v < 256^8 from hv), written, writeLE]
  rfl

public theorem load_byte (l : Layout) (s : State) (p : Nat) (v : UInt8)
    (hp : l.buffer ≤ p ∧ p < l.buffer + 9) (hv : byteAt? s p = some v) :
    load l s p = .ok (v.toNat, read s p v.toNat) := by
  unfold byteAt? at hv
  split at hv
  next h =>
    have hb : backed s p 1 := by
      by_cases hs : p - s.base < s.bytes.size
      · exact ⟨h, by omega⟩
      · simp [hs] at hv
    simp [load, buffer_region _ _ _ _ hb hp, hv, read]
    rfl
  next => cases hv

public theorem effect_written (s : State) (tag : Tag) (p n v : Nat) (hb : backed s p n) :
    Expected.effect s ⟨.store, tag, p, n, v⟩ = .ok (written s tag p n v) := by
  have lower := hb.1
  have upper : p - s.base + n ≤ s.bytes.size := by have := hb.2; omega
  simp [Expected.effect, Nat.not_lt_of_ge lower, Nat.not_lt_of_ge upper,
    written, writeLE_spec, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  rfl

end Silmaril.Machine.Ghidra.Varint.Short.Proofs
