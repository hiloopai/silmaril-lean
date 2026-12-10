module

public import Silmaril.Proofs.Machine.X86.SqliteVarint.Decode

public section

namespace Silmaril.Proofs.Machine.X86.SqliteVarint

open Silmaril.X86 Silmaril.X86.SqliteVarint
open Silmaril.Machine.Ghidra.Varint
open Silmaril.Process (Memory)

attribute [local irreducible] instruction codecImage

variable {s : State} {m u : Memory} {a b : Byte}

private def sx (sz : Ext.Sz) (a : Byte) := (a.signExtend sz.bits).setWidth 64

set_option maxRecDepth 4000 in
private theorem sxByte (sz : Ext.Sz) (a : Byte) : (sx sz a).setWidth 8 = a := by
  apply BitVec.eq_of_toNat_eq
  simp only [sx, BitVec.toNat_setWidth, BitVec.toNat_signExtend]
  have ha := a.isLt
  cases sz <;> simp only [Ext.Sz.bits] <;> split <;> omega

private theorem sxLow (sz : Ext.Sz) (a : Byte) (lo : a.toNat < 128) :
    (sx sz a).toNat = a.toNat := by
  have hm : a.msb = false := by simp [BitVec.msb_eq_decide]; omega
  simp only [sx, BitVec.signExtend_eq_setWidth_of_msb_false hm, BitVec.toNat_setWidth]
  cases sz <;> simp only [Ext.Sz.bits] <;> omega

private theorem loadStep {sz : Ext.Sz} {r : Reg} {off : BitVec 32} {p dest : Word} {k fuel : Nat}
    {es n} (hd : instruction codecImage s.rip = some (.movx true sz .b r (addr .rdi off), k))
    (ha : (Ext.Mem.ofReg .rdi none off).addr s (s.rip + BitVec.ofNat 64 k) = p)
    (hb : p = 16#64 ∨ p = 17#64) (hi : s.rip + BitVec.ofNat 64 k = dest)
    (hv : Ext.loadN m p 1 = some (a.setWidth 64))
    (h : Path fuel (ip (s.write r (sx sz a)) dest) m es n u) :
    Path (fuel+1) s m (getB p.toNat a.toNat :: es) n u := by
  apply prefixStep (xs := [getB p.toNat a.toNat]) hd (by simp) ?_ ?_ h
  · simp only [Ext.exec, Ext.readNarrow, addr, ha, Ext.Narrow.bytes, hv, Option.map_some]
    rw [hi]
    simp [Ext.retire, Ext.Narrow.bits, Ext.Sz.write, ip, sx]
  · simp only [effects, MemEvent.extAccesses, MemEvent.rmEv, MemEvent.memEv, addr, ha]
    have hlt := a.isLt
    rcases hb with rfl | rfl <;>
      simp [annotate, Ext.Narrow.bytes, getB] <;> rw [hv] <;> simp <;> omega

private def tested (s : State) (a : Byte) (pc : Word) : State :=
  {s with rip := pc, flags := Ext.logicFlagsN a}

private theorem testStep (r : Reg) {pc : Word} (hv : (s.read r).setWidth 8 = a)
    (hi : s.rip + 2 = pc) :
    Ext.exec (.test8 (.reg r) r) s m 2 = .ok (tested s a pc) m := by
  simp only [Ext.exec, Ext.readNarrow, Ext.Narrow.bits, Option.map_some, Ext.retire]
  change Ext.Result.ok {s with rip := s.rip+2, flags := Ext.logicFlagsN (
    ((s.read r).setWidth 8 &&& (s.read r).setWidth 8))} m = _
  rw [hi, hv, BitVec.and_self]; rfl

private theorem branch (s : State) (pc : Word) (dv : BitVec 32) (a : Byte) :
    Ext.exec (.jcc .ns dv) (tested s a pc) m 6 =
    .ok (ip (tested s a pc) (if a.toNat < 128 then pc + 6 + dv.signExtend 64 else pc + 6)) m := by
  by_cases h : a.toNat < 128
  · have hm : a.msb = false := by simp [BitVec.msb_eq_decide]; omega
    simp [Ext.exec, Ext.Cond.eval, Ext.kNot, Ext.logicFlagsN, tested, ip, h, hm]
  · have hm : a.msb = true := by simp [BitVec.msb_eq_decide]; omega
    simp [Ext.exec, Ext.Cond.eval, Ext.kNot, Ext.logicFlagsN, tested, ip, h, hm]

private def readFirst (a : Byte) := ip ((start .get).write .rax (sx .q a)) 276
private def firstTest (a : Byte) :=
  tested (ip (((readFirst a).write .rcx 32).write .rdx 1) 284) a 286

private theorem enter {es n} (hv : Ext.loadN m 16 1 = some (a.setWidth 64))
    (h : Path 11 (ip (firstTest a) (if a.toNat < 128 then 543 else 292)) m es n u) :
    Path 16 (start .get) m (getB 16 a.toNat :: es) n u := by
  apply loadStep (s := start .get) (dest := 276) d272 rfl (.inl rfl) rfl hv
  apply quiet (t := ip ((readFirst a).write .rcx 32) 279) d276 (by decide) rfl rfl
  apply quiet (t := ip (((readFirst a).write .rcx 32).write .rdx 1) 284) d279 (by decide) rfl rfl
  apply quiet (t := firstTest a) d284 (by decide) (testStep .rax (sxByte .q a) rfl) rfl
  exact quiet d286 (by decide) (branch _ 286 251 a) rfl h

private theorem resultStep {v dest : Word} {fuel n}
    (hd : instruction codecImage s.rip = some (.mov .q (addr .rcx) .rax, 3))
    (ha : (Ext.Mem.ofReg .rcx none 0).addr s (s.rip + BitVec.ofNat 64 3) = 32#64)
    (hi : s.rip + BitVec.ofNat 64 3 = dest) (hx : s.read .rax = v)
    (hw : Ext.storeN m 32#64 8 v = some u) (hv : Ext.loadN u 32#64 8 = some v)
    (h : Path fuel (ip s dest) u [] n u) :
    Path (fuel+1) s m [putW v.toNat] n u := by
  apply prefixStep (xs := [putW v.toNat]) hd (by simp) ?_ ?_ h
  · simp only [Ext.exec, Ext.writeRM, addr, ha, Ext.Sz.read, Ext.Sz.bits, Ext.Sz.bytes,
      BitVec.setWidth_eq, hx, hw, Option.map_some]
    rw [hi]; rfl
  · simp only [effects, MemEvent.extAccesses, MemEvent.rmEv, MemEvent.memEv, addr, ha]
    simp [annotate, Ext.Sz.bytes, putW, hv]

theorem getOne (lo : a.toNat < 128) (ha : Ext.loadN m 16 1 = some (a.setWidth 64))
    (hw : Ext.storeN m 32 8 (BitVec.ofNat 64 a.toNat) = some u)
    (hv : Ext.loadN u 32 8 = some (BitVec.ofNat 64 a.toNat)) (hl : PopOK u) :
    Path 16 (start .get) m [getB 16 a.toNat, putW a.toNat] 1 u := by
  apply enter ha
  rw [ite_eq_left lo]
  let q := ip (firstTest a) 543
  rw [← sxLow .q a lo] at hw hv ⊢
  rw [BitVec.ofNat_toNat] at hw hv
  apply resultStep (s := q) (dest := 546) d543 rfl rfl rfl hw hv
  apply quiet (t := ip (q.write .rax 1) 548) d546 (by decide) rfl rfl
  exact ret d548 rfl rfl hl

private def readSecond (a b : Byte) := ip ((firstTest a).write .rdx (sx .d b)) 296
private def zx (a : Byte) := ((a.setWidth 32).setWidth 64)
private def secondTest (a b : Byte) :=
  tested (ip ((readSecond a b).write .rax (zx a)) 299) b 301

private theorem enterTwo {es n} (hi : 128 ≤ a.toNat) (lo : b.toNat < 128)
    (ha : Ext.loadN m 16 1 = some (a.setWidth 64)) (hb : Ext.loadN m 17 1 = some (b.setWidth 64))
    (h : Path 7 (ip (secondTest a b) 552) m es n u) :
    Path 16 (start .get) m (getB 16 a.toNat :: getB 17 b.toNat :: es) n u := by
  apply enter ha
  rw [ite_eq_right (by omega)]
  apply loadStep (s := ip (firstTest a) 292) (dest := 296) d292 rfl (.inr rfl) rfl hb
  apply quiet (s := readSecond a b) (t := ip ((readSecond a b).write .rax (zx a)) 299)
    d296 (by decide) ?_ rfl
  · apply quiet (t := secondTest a b) d299 (by decide) (testStep .rdx (sxByte .d b) rfl) rfl
    apply quiet d301 (by decide) ?_ rfl h
    rw [secondTest, branch, ite_eq_left lo]; rfl
  · change Ext.Result.ok (ip ((readSecond a b).write .rax (zx ((sx .q a).setWidth 8))) 299) m = _
    rw [sxByte]

private def sh (a : Byte) := (zx a).setWidth 32 <<< 7
private def mask (a : Byte) := ((sh a).setWidth 64).setWidth 32 &&& 0x3f80#32
private def merged (a b : Byte) :=
  (((mask a).setWidth 64).setWidth 32 ||| (sx .d b).setWidth 32).setWidth 64

private theorem pairNat (hi : 128 ≤ a.toNat) (lo : b.toNat < 128) :
    (merged a b).toNat = (a.toNat - 128) * 128 + b.toNat := by
  have ha := a.isLt
  have h : (sh a).toNat = a.toNat * 128 := by
    simp only [sh, zx, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    omega
  have hm : (mask a).toNat = (a.toNat-128)*128 := by
    rw [mask, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_setWidth, h]
    rw [show a.toNat*128 % 2^64 % 2^32 = a.toNat*128 by omega]
    change (a.toNat * 2^7 &&& (2^7 - 1) * 2^7) = _
    rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_and_distrib,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
    omega
  simp only [merged, BitVec.toNat_setWidth, BitVec.toNat_or, hm, sxLow .d b lo]
  rw [show (a.toNat-128)*128 % 2^64 % 2^32 = (a.toNat-128)*2^7 by omega,
      Nat.mod_eq_of_lt (show b.toNat < 2^32 by omega), ← Nat.shiftLeft_eq,
      ← Nat.shiftLeft_add_eq_or_of_lt (i := 7) lo, Nat.shiftLeft_eq]
  omega

theorem getTwo (hi : 128 ≤ a.toNat) (lo : b.toNat < 128)
    (ha : Ext.loadN m 16 1 = some (a.setWidth 64)) (hb : Ext.loadN m 17 1 = some (b.setWidth 64))
    (hw : Ext.storeN m 32 8 (BitVec.ofNat 64 ((a.toNat - 128) * 128 + b.toNat)) = some u)
    (hv : Ext.loadN u 32 8 = some (BitVec.ofNat 64 ((a.toNat - 128) * 128 + b.toNat))) (hl : PopOK u) :
    Path 16 (start .get) m [getB 16 a.toNat, getB 17 b.toNat, putW ((a.toNat - 128) * 128 + b.toNat)] 2 u := by
  apply enterTwo hi lo ha hb
  let s := secondTest a b
  let p := { s.write .rax ((sh a).setWidth 64) with
             rip := 555
             flags := Ext.ShiftOp.shl.flags ((zx a).setWidth 32) 7 s.flags }
  let q := { p.write .rax ((mask a).setWidth 64) with rip := 560, flags := Ext.logicFlagsN (mask a) }
  let r := { q.write .rax (merged a b) with
             rip := 562
             flags := Ext.logicFlagsN (((mask a).setWidth 64).setWidth 32 ||| (sx .d b).setWidth 32) }
  let t := ip (r.write .rdx 2) 567
  apply quiet (t := p) d552 (by decide) rfl rfl
  apply quiet (t := q) d555 (by decide) rfl rfl
  apply quiet (t := r) d560 (by decide) rfl rfl
  apply quiet (t := t) d562 (by decide) rfl rfl
  rw [← pairNat hi lo] at hw hv ⊢
  rw [BitVec.ofNat_toNat] at hw hv
  apply resultStep (s := t) (dest := 570) d567 rfl rfl rfl hw hv
  apply quiet (t := ip (t.write .rax 2) 572) d570 (by decide) rfl rfl
  exact ret d572 rfl rfl hl

end Silmaril.Proofs.Machine.X86.SqliteVarint
