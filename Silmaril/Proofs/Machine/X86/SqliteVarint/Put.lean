module

public import Silmaril.Proofs.Machine.X86.SqliteVarint.Decode

public section

namespace Silmaril.Proofs.Machine.X86.SqliteVarint

open Silmaril.X86 Silmaril.X86.SqliteVarint
open Silmaril.Machine.Ghidra.Varint
open Silmaril.Process (Memory)

attribute [local irreducible] instruction codecImage

variable {x : UInt64} {m t u : Memory} {s : State}

private def cmp (s : State) (v pc : Word) : State :=
  { s with flags := Ext.subFlagsN (s.read .rsi) v, rip := pc }

private theorem test (s : State) (v pc : Word) :
    Ext.Cond.be.eval (cmp s v pc).flags = some (decide ((s.read .rsi).toNat ≤ v.toNat)) := by
  change Ext.Cond.be.eval (Ext.subFlagsN _ _) = _
  rw [Ext.eval_subFlagsN (w := 63)]
  exact congrArg some BitVec.ule_eq_decide

private def headPut (x : UInt64) := cmp (start (.put x)) 127 196

private theorem enter {es n} (h : Path 14
    (ip (headPut x) (if x.toNat < 128 then 248 else 198)) m es n u) :
    Path 16 (start (.put x)) m es n u := by
  apply quiet (t := headPut x) d192 (by decide) ?_ rfl
  · apply quiet d196 (by decide) ?_ rfl h
    have ht := test (start (.put x)) 127 196
    change Ext.Cond.be.eval (headPut x).flags = some (decide (x.toNat ≤ 127)) at ht
    simp only [Ext.exec, ht]
    by_cases lo : x.toNat < 128
    · simp [lo, show x.toNat ≤ 127 by omega, ip, headPut, cmp]
    · simp [lo, show ¬ x.toNat ≤ 127 by omega, ip, headPut, cmp]
  · simp [Ext.exec, Ext.aluStep, Ext.retire, Ext.readRM, Ext.Sz.read,
      headPut, cmp, start, entry, Ext.AluOp.flagsN]

def byteWord (v : Word) := (v.setWidth 8).setWidth 64

private theorem storeStep {r : Reg} {off : BitVec 32} {a dest : Word} {k fuel v : Nat}
    {es n} (hd : instruction codecImage s.rip = some (.store .b (addr .rdi off) r, k))
    (ha : (Ext.Mem.ofReg .rdi none off).addr s (s.rip + BitVec.ofNat 64 k) = a)
    (hb : a = 16#64 ∨ a = 17#64)
    (hi : s.rip + BitVec.ofNat 64 k = dest)
    (hw : Ext.storeN m a 1 (byteWord (s.read r)) = some t)
    (hv : Ext.loadN t a 1 = some (BitVec.ofNat 64 v)) (bound : v < 256)
    (h : Path fuel (ip s dest) t es n u) :
    Path (fuel+1) s m (putB a.toNat v :: es) n u := by
  apply prefixStep (xs := [putB a.toNat v]) hd (by simp) ?_ ?_ h
  · simp only [Ext.exec, Ext.writeNarrow, addr, ha]
    change Ext.retire _ ((Ext.storeN m a 1 (byteWord (s.read r))).map _) = _
    rw [hw, hi]; rfl
  · simp only [effects, MemEvent.extAccesses, MemEvent.rmEv, MemEvent.memEv, addr, ha]
    rcases hb with rfl | rfl <;>
      simp [annotate, Ext.Narrow.bytes, putB] <;> rw [hv] <;>
      simp <;> omega

theorem putOne (lo : x.toNat < 128) (hw : Ext.storeN m 16 1 (byteWord x.toBitVec) = some u)
    (hv : Ext.loadN u 16 1 = some (BitVec.ofNat 64 x.toNat)) (hl : PopOK u) :
    Path 16 (start (.put x)) m [putB 16 x.toNat] 1 u := by
  apply enter
  rw [ite_eq_left lo]
  let q := ip (headPut x) 248
  apply storeStep (s := q) (dest := 251) d248 rfl (.inl rfl) rfl hw hv (by omega)
  apply quiet (t := ip (q.write .rax 1) 256) d251 (by decide) rfl rfl
  exact ret d256 rfl rfl hl

private def secondPut (x : UInt64) := cmp (headPut x) 16383 205

private theorem enterTwo {es n} (hi : 128 ≤ x.toNat) (short : x.toNat < 16384)
    (h : Path 12 (ip (secondPut x) 216) m es n u) :
    Path 16 (start (.put x)) m es n u := by
  apply enter
  rw [ite_eq_right (by omega)]
  apply quiet (t := secondPut x) d198 (by decide) ?_ rfl
  · apply quiet d205 (by decide) ?_ rfl h
    have ht := test (headPut x) 16383 205
    change Ext.Cond.be.eval (secondPut x).flags = some (decide (x.toNat ≤ 16383)) at ht
    simp only [Ext.exec, ht]
    simp [show x.toNat ≤ 16383 by omega, secondPut, ip, cmp]
  · simp [Ext.exec, Ext.aluStep, Ext.retire, Ext.readRM, Ext.Sz.read,
      secondPut, cmp, ip, State.read, Ext.AluOp.flagsN]

private def logic (s : State) (r : Reg) (v : BitVec 32) (dest : Word) :=
  { s.write r (v.setWidth 64) with rip := dest, flags := Ext.logicFlagsN v }

private def low (x : UInt64) := x.toBitVec.setWidth 32 &&& 127#32
private def high (x : UInt64) := (x.toBitVec >>> 7).setWidth 32 ||| 0xffffff80#32

theorem byteNat (v : Word) : (byteWord v).toNat = v.toNat % 256 := by
  simp [byteWord, BitVec.toNat_setWidth]; omega

private theorem lowNat (x : UInt64) : (byteWord ((low x).setWidth 64)).toNat = x.toNat % 128 := by
  rw [byteNat, BitVec.toNat_setWidth, low, BitVec.toNat_and, BitVec.toNat_setWidth]
  change ((x.toNat % 2^32 &&& (2^7-1)) % 2^64) % 256 = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem highNat (short : x.toNat < 16384) :
    (byteWord ((high x).setWidth 64)).toNat = 128 + x.toNat / 128 := by
  rw [byteNat, BitVec.toNat_setWidth, high, BitVec.toNat_or, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  let a := x.toNat / 128
  have small : a < 128 := by unfold a; omega
  change ((a % 2^32 ||| 0xffffff80) % 2^64) % 256 = 128 + a
  rw [Nat.mod_eq_of_lt (show a < 2^32 by omega)]
  have h : (a ||| 0xffffff80) % 256 = a % 256 ||| 128 := Nat.or_mod_two_pow (n := 8)
  have bit : a ||| 128 = a + 128 := Nat.or_two_pow_eq_add_of_lt (n := 7) small
  rw [show a % 256 = a by omega, bit] at h
  omega

theorem putTwo (hi : 128 ≤ x.toNat) (short : x.toNat < 16384)
    (hw : Ext.storeN m 17 1 (BitVec.ofNat 64 (x.toNat % 128)) = some t)
    (hv : Ext.loadN t 17 1 = some (BitVec.ofNat 64 (x.toNat % 128)))
    (hw' : Ext.storeN t 16 1 (BitVec.ofNat 64 (128 + x.toNat / 128)) = some u)
    (hv' : Ext.loadN u 16 1 = some (BitVec.ofNat 64 (128 + x.toNat / 128)))
    (hl : PopOK u) :
    Path 16 (start (.put x)) m [putB 17 (x.toNat % 128), putB 16 (128 + x.toNat / 128)] 2 u := by
  apply enterTwo hi short
  let a := ip ((secondPut x).write .rax x.toBitVec) 219
  let b := logic a .rsi (low x) 222
  let c := { b.write .rax (x.toBitVec >>> 7) with
             rip := 226
             flags := Ext.ShiftOp.shr.flags x.toBitVec 7 b.flags }
  let d := logic c .rax (high x) 233
  apply quiet (t := a) d216 (by decide) ?_ rfl
  · apply quiet (t := b) d219 (by decide) rfl rfl
    apply quiet (t := c) d222 (by decide) ?_ rfl
    · have lowByte : byteWord (c.read .rsi) = BitVec.ofNat 64 (x.toNat % 128) := by
        rw [← lowNat x, BitVec.ofNat_toNat]; rfl
      apply storeStep (s := c) (dest := 230) d226 rfl (.inr rfl) rfl (by rw [lowByte]; exact hw) hv (by omega)
      apply quiet (t := d) d230 (by decide) rfl rfl
      have highByte : byteWord (d.read .rax) = BitVec.ofNat 64 (128 + x.toNat / 128) := by
        rw [← highNat short, BitVec.ofNat_toNat]; rfl
      apply storeStep (s := d) (dest := 235) d233 rfl (.inl rfl) rfl (by rw [highByte]; exact hw') hv' (by omega)
      apply quiet (t := ip (d.write .rax 2) 240) d235 (by decide) rfl rfl
      exact ret d240 rfl rfl hl
    · rfl
  · rfl

end Silmaril.Proofs.Machine.X86.SqliteVarint
