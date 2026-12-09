module

public import ShortVeir.Calls
import ShortVeir.Put1
import ShortVeir.Put2
import ShortVeir.Get1
import ShortVeir.Get2

namespace ShortVeir
open Veir

@[expose] public def initial (pc x : Nat) : Frame := ⟨0, emitted.entry, inputs pc x, []⟩

@[expose] public def present (m : MemoryState) (i : Nat) (a : UInt8) :=
  m.byte (65536 + i.toUInt64) = ⟨a,0⟩ ∧ m.byte (65632 + i.toUInt64) = ⟨255,0⟩

set_option maxRecDepth 8192

open Put1 in
public theorem planPut1 (x : Nat) (hx : x < 128)
    (m : MemoryState) (obj : m.objects = objects) :
    Plan (initial 192 x) m 10
      [event 1 0 16 1 x]
      (save m 16 1 x) 1 := by
  have e97 : (f97 x).args = event 1 0 16 1 x := by
    simp [f97, event, bv, word]
    apply BitVec.eq_of_toNat_eq
    simp <;> omega
  rw [← e97]
  let m97 := save m 16 1 x
  exact Plan.next (s0 x m) <|
    Plan.next (s1 x m) <|
    Plan.next (s2 x m) <|
    Plan.next (s76 x m) <|
    Plan.next (s77 x m (below x 127 (by omega) (by decide))) <|
    Plan.next (s95 x m) <|
    Plan.next (s96 x m obj (by simp [bv, word])) <|
    Plan.next (s97 x m97) <|
    Plan.next (s98 x m97) <|
    Plan.ret (s99 x m97)

open Put2 in
public theorem planPut2 (x : Nat) (hl : 128 ≤ x) (hx : x < 16384)
    (m : MemoryState) (obj : m.objects = objects) :
    Plan (initial 192 x) m 19
      [event 1 0 17 1 (x % 128), event 1 0 16 1 (128 + x / 128)]
      (save (save m 17 1 (x % 128)) 16 1 (128 + x / 128)) 2 := by
  have e87 : (f87 x).args = event 1 0 17 1 (x % 128) := by
    simp [f87, event, bv, word, digit]
    apply BitVec.eq_of_toNat_eq
    simp <;> omega
  have e91 : (f91 x).args = event 1 0 16 1 (128 + x / 128) := by
    simp [f91, event, bv, word, lead x hx]
    apply BitVec.eq_of_toNat_eq
    simp <;> omega
  rw [← e87, ← e91]
  let m87 := save m 17 1 (x % 128)
  let m91 := save m87 16 1 (128 + x / 128)
  exact Plan.next (s0 x m) <|
    Plan.next (s1 x m) <|
    Plan.next (s2 x m) <|
    Plan.next (s76 x m) <|
    Plan.next (s77 x m (above x hl hx)) <|
    Plan.next (s78 x m) <|
    Plan.next (s79 x m (below x 16383 (by omega) (by decide))) <|
    Plan.next (s82 x m) <|
    Plan.next (s83 x m) <|
    Plan.next (s84 x m) <|
    Plan.next (s85 x m) <|
    Plan.next (s86 x m obj (by simp [bv, word, digit])) <|
    Plan.next (s87 x m87) <|
    Plan.next (s88 x m87) <|
    Plan.next (s89 x m87) <|
    Plan.next (s90 x m87 obj (by simp [bv, word, lead x hx])) <|
    Plan.next (s91 x m91) <|
    Plan.next (s92 x m91) <|
    Plan.ret (s93 x m91)

open Get1 in
public theorem planGet1 (a : UInt8) (ha : a.toNat < 128)
    (m : MemoryState) (obj : m.objects = objects) (a16 : present m 16 a) :
    Plan (initial 272 0) m 15
      [event 0 0 16 1 a.toNat, event 1 1 32 8 a.toNat]
      (save m 32 8 a.toNat) 1 := by
  have e105 : (f105 a).args = event 0 0 16 1 a.toNat := by
    simp [f105, event, bv, word]
    apply BitVec.eq_of_toNat_eq
    simp <;> omega
  have e195 : (f195 a).args = event 1 1 32 8 a.toNat := by
    simp [f195, event, bv, word, positive a 64 ha]
  rw [← e105, ← e195]
  let m195 := save m 32 8 a.toNat
  exact Plan.next (s0 a m) <|
    Plan.next (s1 a m) <|
    Plan.next (s102 a m) <|
    Plan.next (s103 a m obj a16.2) <|
    Plan.next (s104 a m obj a16.1) <|
    Plan.next (s105 a m) <|
    Plan.next (s106 a m) <|
    Plan.next (s107 a m) <|
    Plan.next (s108 a m) <|
    Plan.next (s109 a m (by simp [bv, word, signLow, sign, show ¬128 ≤ a.toNat by omega])) <|
    Plan.next (s193 a m) <|
    Plan.next (s194 a m obj (by simp [bv, word, positive a 64 ha]) (by omega)) <|
    Plan.next (s195 a m195) <|
    Plan.next (s196 a m195) <|
    Plan.ret (s197 a m195 (by simp [bv, word]))

open Get2 in
public theorem planGet2 (a b : UInt8) (ha : 128 ≤ a.toNat) (hb : b.toNat < 128)
    (m : MemoryState) (obj : m.objects = objects) (a16 : present m 16 a) (b17 : present m 17 b) :
    Plan (initial 272 0) m 26
      [event 0 0 16 1 a.toNat, event 0 0 17 1 b.toNat, event 1 1 32 8 ((a.toNat - 128) * 128 + b.toNat)]
      (save m 32 8 ((a.toNat - 128) * 128 + b.toNat)) 2 := by
  have e105 : (f105 a b).args = event 0 0 16 1 a.toNat := by
    simp [f105, event, bv, word]
    apply BitVec.eq_of_toNat_eq
    simp <;> omega
  have e113 : (f113 a b).args = event 0 0 17 1 b.toNat := by
    simp [f113, event, bv, word]
    apply BitVec.eq_of_toNat_eq
    simp <;> omega
  have := a.toNat_lt
  have e205 : (f205 a b).args = event 1 1 32 8 ((a.toNat - 128) * 128 + b.toNat) := by
    simp [f205, event, bv, word, signLow, merge a b ha hb]
    apply BitVec.eq_of_toNat_eq
    simp <;> omega
  rw [← e105, ← e113, ← e205]
  let m205 := save m 32 8 ((a.toNat - 128) * 128 + b.toNat)
  exact Plan.next (s0 a b m) <|
    Plan.next (s1 a b m) <|
    Plan.next (s102 a b m) <|
    Plan.next (s103 a b m obj a16.2) <|
    Plan.next (s104 a b m obj a16.1) <|
    Plan.next (s105 a b m) <|
    Plan.next (s106 a b m) <|
    Plan.next (s107 a b m) <|
    Plan.next (s108 a b m) <|
    Plan.next (s109 a b m (by simp [bv, word, signLow, sign, ha])) <|
    Plan.next (s110 a b m) <|
    Plan.next (s111 a b m obj b17.2) <|
    Plan.next (s112 a b m obj b17.1) <|
    Plan.next (s113 a b m) <|
    Plan.next (s114 a b m) <|
    Plan.next (s115 a b m) <|
    Plan.next (s116 a b m (by simp [bv, word, signLow, sign, show ¬128 ≤ b.toNat by omega])) <|
    Plan.next (s199 a b m) <|
    Plan.next (s200 a b m) <|
    Plan.next (s201 a b m) <|
    Plan.next (s202 a b m) <|
    Plan.next (s203 a b m) <|
    Plan.next (s204 a b m obj (by simp [bv, word, signLow, merge a b ha hb]; apply BitVec.eq_of_toNat_eq; simp; omega) (by have := a.toNat_lt; omega)) <|
    Plan.next (s205 a b m205) <|
    Plan.next (s206 a b m205) <|
    Plan.ret (s207 a b m205 (by simp [bv, word]))

end ShortVeir
