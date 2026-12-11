module

public import Silmaril.Proofs.Machine.X86.SqliteVarint.Path

@[expose] public section

namespace Silmaril.Proofs.Machine.X86.SqliteVarint

open Silmaril.X86 Silmaril.X86.SqliteVarint
open Silmaril.Machine.Ghidra.Varint
open Silmaril.Process (Memory)
open Silmaril.Machine.LittleEndian (wordByte encodeWords)

variable {m : Memory} {s : Codec.State}

private def pack (xs : Array (Option UInt8)) : Nat → Silmaril.Process.ByteMemory
  | 0 => {}
  | i+1 =>
    let m := pack xs i
    match xs[i]?.join with
    | some v => m.insert i v.toBitVec
    | none => m

private theorem pack_get (xs : Array (Option UInt8)) (n i : Nat) :
    (pack xs n).get? i = if i < n then xs[i]?.join.map UInt8.toBitVec else none := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack]
    rw [Std.ExtHashMap.get?_eq_getElem?] at ih
    by_cases h : n = i
    · subst n
      cases he : xs[i]?.join <;> simp [ih]
    · have ht : i < n+1 ↔ i < n := by omega
      cases he : xs[n]?.join <;> simp [ht, h, Std.ExtHashMap.getElem?_insert, ih]

theorem representable (base : s.base = 0) (size : 80 ≤ s.bytes.size) :
    ∃ m, Represents s m := by
  refine ⟨⟨regions, pack s.bytes s.bytes.size⟩, base, size, rfl, ?_⟩
  intro i
  rw [pack_get]
  split
  · rfl
  · simp [Array.getElem?_eq_none (by omega : s.bytes.size ≤ i)]

theorem uniqueBytes {s t : Codec.State} (rs : Represents s m) (rt : Represents t m)
    (size : s.bytes.size = t.bytes.size) : s.bytes = t.bytes := by
  apply Array.ext size
  intro i h g
  have eq := (rs.atByte i).symm.trans (rt.atByte i)
  rw [Array.getElem?_eq_getElem h, Array.getElem?_eq_getElem g] at eq
  cases hs : s.bytes[i] <;> cases ht : t.bytes[i] <;> simp_all [UInt8.toBitVec_inj]

private theorem span {a : Silmaril.Process.Access} {p k : Nat}
    (r : Represents s m) (check : (Memory.mk regions {}).Permitted a p k) :
    m.Permitted a p k := by
  unfold Memory.Permitted
  rw [Silmaril.X86.Memory.checkSpan_congr (second := ⟨regions, {}⟩) r.maps]
  exact check

theorem readSlot {p : Nat} {v : Word} (r : Represents s m) (slot : Slot s p v)
    (hp : p = 8 ∨ p = 72) : m.readBytes p 8 = some (encodeWords [v]) := by
  have h : m.Permitted .read p (Ext.leBytes v 8).length := by
    rw [Ext.length_leBytes]
    apply span r
    rcases hp with rfl | rfl <;> rfl
  have hw := Memory.readWith_eq m .read p (Ext.leBytes v 8) h (by
    intro i hi
    rw [r.atByte, slot ⟨i, by simpa using hi⟩]
    simp only [Ext.leBytes, List.getElem_ofFn])
  simpa [Memory.readBytes, Ext.leBytes_eight] using hw

theorem readByte {p : Word} {a : UInt8} (r : Represents s m)
    (hp : p = 16 ∨ p = 17) (ha : s.bytes[p.toNat]?.join = some a) :
    Ext.loadN m p 1 = some (a.toBitVec.setWidth 64) := by
  have h : m.Permitted .read p.toNat 1 := by
    apply span r
    rcases hp with rfl | rfl <;> rfl
  have hw := Memory.readWith_eq m .read p.toNat [a.toBitVec] h (by
    intro i hi
    have : i = 0 := by simpa using hi
    subst i
    rw [Nat.add_zero, r.atByte, ha]; rfl)
  change m.readBytes p.toNat 1 = _ at hw
  simp only [Ext.loadN, hw, Option.map_some, Ext.leValue, Nat.mul_zero, Nat.add_zero,
    BitVec.ofNat_toNat]

/-- This is the byte edit in Codec.store at base zero. -/
def patch (xs : Array (Option UInt8)) (p k v : Nat) :=
  (List.range k).foldl (fun acc i =>
    acc.setIfInBounds (p+i) (some (v / 256^i).toUInt8)) xs

theorem patch_succ (xs) (p k v) :
    patch xs p (k+1) v = (patch xs p k v).setIfInBounds (p+k) (some (v / 256^k).toUInt8) := by
  simp [patch, List.range_succ]

@[simp] theorem patch_size (xs) (p k v) : (patch xs p k v).size = xs.size := by
  induction k with
  | zero => rfl
  | succ k ih => simp [patch_succ, ih]

theorem patch_out (xs) (p k v i) (h : i < p ∨ p+k ≤ i) :
    (patch xs p k v)[i]? = xs[i]? := by
  induction k with
  | zero => rfl
  | succ k ih => rw [patch_succ, Array.getElem?_setIfInBounds_ne (by omega), ih (by omega)]

theorem patch_in (xs) (p k v i) (hi : i < k) (hb : p+k ≤ xs.size) :
    (patch xs p k v)[p+i]? = some (some (v / 256^i).toUInt8) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [patch_succ]
    by_cases e : k = i
    · subst k; rw [Array.getElem?_setIfInBounds_self, patch_size, ite_eq_left (by omega)]
    · rw [Array.getElem?_setIfInBounds_ne (by omega), ih (by omega) (by omega)]

private theorem word_byte (v : Word) (i : Nat) :
    wordByte v i = (v.toNat / 256^i).toUInt8.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [wordByte, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.pow_mul]
  rfl

def stored (s : Codec.State) (e : Codec.Event) : Codec.State :=
  { s with bytes := patch s.bytes e.addr e.size e.value, events := s.events.push e }

def loaded (s : Codec.State) (e : Codec.Event) : Codec.State :=
  { s with events := s.events.push e }

variable {p k v : Nat} {e : Codec.Event}

theorem rep_load (r : Represents s m) : Represents (loaded s e) m :=
  ⟨r.base, r.size, r.maps, r.atByte⟩

theorem slot_store (hs : Slot s 72 4096) (he : e.addr + e.size ≤ 72) :
    Slot (stored s e) 72 4096 := by
  intro i
  change (patch _ _ _ _)[72+i.val]?.join.map _ = _
  rw [patch_out _ _ _ _ _ (by omega)]
  exact hs i

theorem store_memory (r : Represents s m) (range : e.addr+e.size ≤ 80)
    (bound : e.value < 2^64) (fits : e.value < 2^(8*e.size))
    (rd : (Memory.mk regions {}).Permitted .read e.addr e.size)
    (wr : (Memory.mk regions {}).Permitted .write e.addr e.size) :
    let a := BitVec.ofNat 64 e.addr
    let val := BitVec.ofNat 64 e.value
    ∃ t, Ext.storeN m a e.size val = some t ∧ Ext.loadN t a e.size = some val ∧
      Represents (stored s e) t := by
  intro a val
  have ap : a.toNat = e.addr := Nat.mod_eq_of_lt (by omega)
  have vp : val.toNat = e.value := Nat.mod_eq_of_lt bound
  let t := {m with bytes := Memory.install m.bytes e.addr (Ext.leBytes val e.size)}
  have hw : Ext.storeN m a e.size val = some t := by
    unfold Ext.storeN Memory.writeBytes
    rw [ap, Ext.length_leBytes, ite_eq_left (show m.checkSpan .write _ _ = true from span r wr)]
  have hv := Ext.loadN_storeN hw (ap ▸ span r rd)
  rw [vp, Nat.mod_eq_of_lt fits] at hv
  refine ⟨t, hw, hv, r.base, by simp [stored, r.size], r.maps, ?_⟩
  intro i
  change (Memory.install _ _ _).get? i = (patch _ _ _ _)[i]?.join.map _
  by_cases out : i < e.addr ∨ e.addr+e.size ≤ i
  · rw [patch_out _ _ _ _ _ out, Memory.install_outside _ _ _ _ (by simpa using out), r.atByte]
  · obtain ⟨j, hj, rfl⟩ : ∃ j, j < e.size ∧ i = e.addr+j := ⟨i-e.addr, by omega, by omega⟩
    rw [patch_in _ _ _ _ _ hj (range.trans r.size), Memory.install_get _ _ _ _ (by simpa using hj)]
    simp only [Ext.leBytes, List.getElem_ofFn, word_byte, vp]; rfl

theorem writeB (r : Represents s m) (hp : p = 16 ∨ p = 17) (h : v < 256) :
    ∃ t, Ext.storeN m (BitVec.ofNat 64 p) 1 (BitVec.ofNat 64 v) = some t ∧
      Ext.loadN t (BitVec.ofNat 64 p) 1 = some (BitVec.ofNat 64 v) ∧
      Represents (stored s (putB p v)) t := by
  rcases hp with rfl | rfl <;>
    exact store_memory (e := putB _ v) r (by simp [putB]) (by simp [putB]; omega) h rfl rfl

theorem writeW (r : Represents s m) (h : v < 2^64) :
    ∃ t, Ext.storeN m 32 8 (BitVec.ofNat 64 v) = some t ∧
      Ext.loadN t 32 8 = some (BitVec.ofNat 64 v) ∧ Represents (stored s (putW v)) t :=
  store_memory (e := putW v) r (by simp [putW]) h h rfl rfl

private theorem bufferRegion {kind} (r : Represents s m) (hp : p = 16 ∨ p = 17) :
    Codec.region layout s kind p 1 = .ok .buffer := by
  have h := r.size
  rcases hp with rfl | rfl <;>
    simp [Codec.region, r.base, layout, show 17 ≤ s.bytes.size by omega,
      show 18 ≤ s.bytes.size by omega] <;> rfl

theorem loadB {a : UInt8} (r : Represents s m) (hp : p = 16 ∨ p = 17)
    (ha : s.bytes[p]?.join = some a) :
    Codec.load layout s p = .ok (a.toNat, loaded s (getB p a.toNat)) := by
  simp [Codec.load, bufferRegion r hp, r.base, ha, loaded, getB]

theorem storeB (r : Represents s m) (hp : p = 16 ∨ p = 17) (h : v < 256) :
    Codec.store layout s p 1 v = .ok (stored s (putB p v)) := by
  simp [Codec.store, bufferRegion r hp, r.base, Nat.mod_eq_of_lt h, stored, patch, putB]

theorem storeW (r : Represents s m) (h : v < 2^64) :
    Codec.store layout s 32 8 v = .ok (stored s (putW v)) := by
  have size := r.size
  have rg : Codec.region layout s .store 32 8 = .ok .result := by
    simp [Codec.region, layout, r.base, show 40 ≤ s.bytes.size by omega]; rfl
  simp [Codec.store, rg, r.base, stored, patch, putW,
    Nat.mod_eq_of_lt (show v < 18446744073709551616 from h)]

end Silmaril.Proofs.Machine.X86.SqliteVarint
