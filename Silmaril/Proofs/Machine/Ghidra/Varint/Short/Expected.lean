module

public import Silmaril.Machine.Ghidra.Varint.Codec.Expected
public import Silmaril.Machine.Ghidra.Varint.Short.Defs
import Silmaril.Proofs.Machine.Ghidra.Varint.Short.Run
import Silmaril.Proofs.Machine.Ghidra.Varint.Short.Writes

/-! Relate the arithmetic specifications to the independent wire, memory
and trace model used for the entire codec. -/

namespace Silmaril.Machine.Ghidra.Varint.Short.Proofs

open Codec

private theorem region_fault (l : Layout) (s : State) (k : Kind) (p n : Nat)
    (h : ¬ backed s p n) : region l s k p n = .error (.bounds k p n) := by
  unfold backed at h
  simp [region, h]
  rfl

private theorem unbacked_store (l : Layout) (s : State) (tag : Tag) (p n v : Nat)
    (h : ¬ backed s p n) (hn : n = 1 ∨ n = 8) :
    Expected.effect s ⟨.store, tag, p, n, v⟩ = store l s p n v := by
  have bad : p < s.base ∨ s.bytes.size < p - s.base + n := by unfold backed at h; omega
  simp [Expected.effect, bad, store, hn, region_fault _ _ _ _ _ h]
  rfl

private theorem effect_byte (l : Layout) (s : State) (p v : Nat)
    (hp : l.buffer ≤ p ∧ p < l.buffer + 9) (hv : v < 256) :
    Expected.effect s ⟨.store, .buffer, p, 1, v⟩ = store l s p 1 v := by
  by_cases hb : backed s p 1
  · rw [effect_written _ _ _ _ _ hb, store_byte _ _ _ _ hb hp hv]
  · exact unbacked_store _ _ _ _ _ _ hb (.inl rfl)

private theorem effect_word (l : Layout) (s : State) (v : Nat)
    (hl : l.valid) (hv : v < 2^64) :
    Expected.effect s ⟨.store, .result, l.result, 8, v⟩ = store l s l.result 8 v := by
  by_cases hb : backed s l.result 8
  · rw [effect_written _ _ _ _ _ hb, store_result _ _ _ hl hb hv]
  · exact unbacked_store _ _ _ _ _ _ hb (.inr rfl)

private theorem encode_one (x : UInt64) (hx : x.toNat < 128) :
    Expected.encode x = [x.toNat.toUInt8] := by
  simp [Expected.encode, show x.toNat < 2^56 by omega, Expected.leading,
    Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hx]

private theorem encode_two (x : UInt64) (h : ¬ x.toNat < 128) (hx : x.toNat < 16384) :
    Expected.encode x = [(128 + x.toNat / 128).toUInt8, (x.toNat % 128).toUInt8] := by
  have small : x.toNat / 128 < 128 := by omega
  simp [Expected.encode, show x.toNat < 2^56 by omega, Expected.leading,
    show x.toNat / 128 ≠ 0 by omega, Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small]

public theorem expected_put (x : UInt64) (s : State) (l : Layout) (hx : x.toNat < 16384) :
    Expected.put false l x s = putSpec x s l := by
  by_cases hl : l.valid
  · by_cases h : x.toNat < 128
    · have hv : x.toNat < 256 := by omega
      simp [Expected.put, Expected.putEvents, encode_one x h, putSpec, hl, h,
        Nat.mod_eq_of_lt hv, effect_byte l _ l.buffer _ (by omega) hv]
    · have lo : x.toNat % 128 < 256 := by omega
      have hi : 128 + x.toNat / 128 < 256 := by omega
      simp [Expected.put, Expected.putEvents, encode_two x h hx, putSpec, hl, h,
        Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt lo,
        effect_byte l _ (l.buffer + 1) _ (by omega) lo, effect_byte l _ l.buffer _ (by omega) hi]
  · simp [Expected.put, putSpec, hl]
    rfl

private theorem fetch_eq (l : Layout) (s : State) (p : Nat)
    (hp : l.buffer ≤ p ∧ p < l.buffer + 9) :
    Expected.fetch p s = (load l s p).map (fun (a, t) => (a.toUInt8, t)) := by
  by_cases lower : p < s.base
  · have hb : ¬ backed s p 1 := by unfold backed; omega
    simp [Expected.fetch, lower, load, region_fault _ _ _ _ _ hb]
    rfl
  by_cases upper : p - s.base < s.bytes.size
  · have hb : backed s p 1 := by unfold backed; omega
    cases h : s.bytes[p - s.base] <;>
      simp [Expected.fetch, lower, load, buffer_region _ _ _ _ hb hp, upper, h,
        bind, Except.bind, Except.map, pure, Except.pure]
    rfl
  · have hb : ¬ backed s p 1 := by unfold backed; omega
    simp [Expected.fetch, lower, upper, load, region_fault _ _ _ _ _ hb]
    rfl

private abbrev reader (l : Layout) (i : Nat) := Expected.fetch (l.buffer + i)

private theorem scan_step (l : Layout) (s : State) (k i acc : Nat) :
    (Expected.scan (reader l) (k + 1) i acc).run s = (do
      let (b, t) ← Expected.fetch (l.buffer + i) s
      let value := acc * 128 + b.toNat % 128
      if b.toNat < 128 then return ((value.toUInt64, i + 1), t)
      (Expected.scan (reader l) k (i + 1) value).run t) := by
  simp only [Expected.scan, StateT.run_bind]
  congr 1
  funext p
  split <;> rfl

private theorem scan_byte (l : Layout) (s t : State) (k i acc a : Nat)
    (hi : i < 9) (h : load l s (l.buffer + i) = .ok (a, t)) :
    (Expected.scan (reader l) (k + 1) i acc).run s =
      if a < 128 then .ok (((acc * 128 + a).toUInt64, i + 1), t)
      else (Expected.scan (reader l) k (i + 1) (acc * 128 + (a - 128))).run t := by
  have ha := (load_ok h).1
  rw [scan_step, fetch_eq l s _ (by omega), h]
  by_cases small : a < 128
  · simp [Except.map, bind, Except.bind, Nat.mod_eq_of_lt ha, small, Nat.mod_eq_of_lt small]
    rfl
  · simp [Except.map, bind, Except.bind, Nat.mod_eq_of_lt ha, small, show a % 128 = a - 128 by omega]

private theorem scan_error (l : Layout) (s : State) (k i acc : Nat) (e : Fault)
    (hi : i < 9) (h : load l s (l.buffer + i) = .error e) :
    (Expected.scan (reader l) (k + 1) i acc).run s = .error e := by
  rw [scan_step, fetch_eq l s _ (by omega), h]
  rfl

public theorem expected_get (s : State) (l : Layout) (hs : shortInput s l) :
    Expected.get l s = getSpec s l := by
  by_cases hl : l.valid
  · simp [Expected.get, getSpec, hl]
    cases ha : load l s l.buffer with
    | error e => rw [scan_error l s 7 0 0 _ (by decide) ha]; rfl
    | ok pair =>
      obtain ⟨a, t⟩ := pair
      rw [scan_byte l s t 7 0 0 _ (by decide) ha]
      by_cases h : a < 128
      · simp [h, bind, Except.bind, Nat.mod_eq_of_lt (show a < 2^64 by omega),
          effect_word l t a hl (by omega)]
      · simp [h, bind, Except.bind]
        cases hb : load l t (l.buffer + 1) with
        | error e => rw [scan_error l t 6 1 _ _ (by decide) hb]
        | ok pair =>
          obtain ⟨b, u⟩ := pair
          have small := second_small hs ha h hb
          have bound : (a - 128) * 128 + b < 2^64 := by have := (load_ok ha).1; omega
          rw [scan_byte l t u 6 1 _ _ (by decide) hb]
          simp [small, Nat.mod_eq_of_lt bound, effect_word l u _ hl bound]
  · simp [Expected.get, getSpec, hl]
    rfl

end Silmaril.Machine.Ghidra.Varint.Short.Proofs
