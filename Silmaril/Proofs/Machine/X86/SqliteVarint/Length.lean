module

public import Silmaril.Machine.X86.SqliteVarint.Defs
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Thms

namespace Silmaril.Proofs.Machine.X86.SqliteVarint

open Silmaril.X86 Silmaril.X86.SqliteVarint
open Silmaril.Machine.Ghidra.Varint (groups measured runLength)
open Silmaril.Process (Memory)
open Silmaril.Machine.LittleEndian (encodeWords)

public theorem stack_linked (link : Word) : Linked (stack link) link := by
  have hp : (stack link).Permitted .read 8 (encodeWords [link]).length := by
    rw [length_encodeWords_singleton]
    rfl
  have h := Memory.readWith_eq (stack link) .read 8 (encodeWords [link]) hp
    (Memory.install_get {} 8 (encodeWords [link]))
  rw [length_encodeWords_singleton] at h
  simp [Linked, Memory.readBytes, h]

private def shr : Ext.Instr := .shift .q .shr (.reg .rdi) (.imm 7)
private def inc : Ext.Instr := .aluI8 .d .add (.reg .rax) 1

/- The decoder reads the included image, including the bytes following an
instruction. These reductions fix the actual lengths used by the executor. -/
set_option maxRecDepth 4000
private theorem d0 : instruction lengthImage 0 = some (shr, 4) := rfl
private theorem d4 : instruction lengthImage 4 = some (.movI32 .rax 1, 5) := rfl
private theorem d9 : instruction lengthImage 9 = some (.jcc8 .e 21, 2) := rfl
private theorem d11 : instruction lengthImage 11 = some (.nop 4, 5) := rfl
private theorem d16 : instruction lengthImage 16 = some (inc, 3) := rfl
private theorem d19 : instruction lengthImage 19 = some (shr, 4) := rfl
private theorem d23 : instruction lengthImage 23 = some (.jcc8 .ne 247, 2) := rfl
private theorem d25 : instruction lengthImage 25 = some (.ret, 1) := rfl
private theorem d32 : instruction lengthImage 32 = some (.ret, 1) := rfl

variable {m : Memory} {link : Word} {s t : State} {fuel n : Nat}

/-- Postcondition shared by the entry block, loop and both return sites. -/
private def Done (m : Memory) (link : Word) (fuel : Nat) (s : State) (n : Nat) : Prop :=
  ∃ fs u, run lengthImage link fuel ⟨s, m⟩ = some (fs, u) ∧
    accesses fs = [⟨.load, 8, 8, false⟩] ∧
    u.core.rip = link ∧ u.core.read .rsp = 16 ∧ u.memory = m ∧ eax u.core = n.toUInt64

private theorem prepend {i : Ext.Instr} {len : Nat}
    (hd : instruction lengthImage s.rip = some (i, len)) (hr : i ≠ .ret)
    (he : Ext.exec i s m len = .ok t m) (ha : MemEvent.extAccesses i s len = [])
    (h : Done m link fuel t n) : Done m link (fuel + 1) s n := by
  obtain ⟨fs, u, hf, hacc, rest⟩ := h
  refine ⟨⟨⟨s, m⟩, i, len, ⟨t, m⟩⟩ :: fs, u, ?_, ?_, rest⟩
  · rw [run, hd]; simp only [he, hr, ↓reduceIte, hf, Option.map_some]
  · simpa only [accesses, List.flatMap_cons, ha, List.nil_append] using hacc

private theorem finish (hl : Linked m link) (hp : s.read .rsp = 8)
    (hd : instruction lengthImage s.rip = some (.ret, 1)) (hn : eax s = n.toUInt64) :
    Done m link (fuel + 1) s n := by
  have hpop : popWord s m = some (link, s.write .rsp 16) := by
    unfold Linked at hl
    unfold popWord
    rw [hp]
    cases hb : m.readBytes 8 8 with
    | none => simp [hb] at hl
    | some bs => simp [hb] at hl; simp [hb, hl]
  let t := { s.write .rsp 16 with rip := link }
  refine ⟨[⟨⟨s, m⟩, .ret, 1, ⟨t, m⟩⟩], ⟨t, m⟩, ?_, ?_, rfl, rfl, rfl, hn⟩
  · rw [run, hd]; simp [Ext.exec, hpop, t]
  · simp [accesses, MemEvent.extAccesses, MemEvent.popEv, hp]

private def pc (s : State) (ip : Word) := { s with rip := ip }

private def shifted (s : State) : State :=
  { s.write .rdi (s.read .rdi >>> 7) with
    flags := Ext.ShiftOp.shr.flags (s.read .rdi) 7 s.flags }

private theorem shiftExec (ip : Word) :
    Ext.exec shr (pc s ip) m 4 = .ok (pc (shifted s) (ip + 4)) m := by
  simp [shr, Ext.exec, Ext.readRM, Ext.writeRM, Ext.Sz.read, Ext.Sz.write,
    Ext.Sz.bits, Ext.Count.raw, Ext.ShiftOp.result, Ext.retire, shifted, pc, State.read, State.write]
  rfl

private def added (s : State) : State :=
  let a := (s.read .rax).setWidth 32
  { s.write .rax ((a + 1).setWidth 64) with flags := Ext.AluOp.flagsN .add a 1 }

private theorem incExec :
    Ext.exec inc (pc s 16) m 3 = .ok (pc (added s) 19) m := rfl

private theorem shrNat (v : Word) : (v >>> 7).toNat = v.toNat / 128 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem zf : (shifted s).flags.zero = some (decide ((s.read .rdi).toNat < 128)) := by
  have h : (s.read .rdi >>> 7) = 0#64 ↔ (s.read .rdi).toNat < 128 := by
    rw [← BitVec.toNat_inj, shrNat]; simp
  simp [shifted, Ext.ShiftOp.flags, Ext.ShiftOp.result, Ext.isZeroN, beq_eq_decide, h]

private def first (s : State) := (shifted s).write .rax 1

private theorem enter (h : Done m link fuel
    (pc (first s) (if (s.read .rdi).toNat < 128 then 32 else 11)) n) :
    Done m link (fuel + 3) (pc s 0) n := by
  apply prepend d0 (by decide) (shiftExec 0) rfl
  apply prepend (t := pc (first s) 9) d4 (by decide) (by rfl) rfl
  apply prepend d9 (by decide) ?_ rfl h
  by_cases hv : (s.read .rdi).toNat < 128 <;>
    simp [Ext.exec, Ext.Cond.eval, pc, first, zf, hv]

private theorem iteration (h : Done m link fuel
    (pc (shifted (added s)) (if (s.read .rdi).toNat < 128 then 25 else 16)) n) :
    Done m link (fuel + 3) (pc s 16) n := by
  apply prepend d16 (by decide) incExec rfl
  apply prepend d19 (by decide) (shiftExec 19) rfl
  apply prepend d23 (by decide) ?_ rfl h
  have he : (added s).read .rdi = s.read .rdi := rfl
  by_cases hv : (s.read .rdi).toNat < 128 <;>
    simp [Ext.exec, Ext.Cond.eval, Ext.kNot, pc, zf, he, hv]

private theorem addNat {a : Nat} (ha : (s.read .rax).toNat = a) (hb : a < 10) :
    ((added s).read .rax).toNat = a + 1 := by
  change ((((s.read .rax).setWidth 32 + 1).setWidth 64) : Word).toNat = a + 1
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, ha, show (1 : BitVec 32).toNat = 1 from rfl]
  omega

/-- k remaining groups fit in 3 * k retirements and a RET. -/
private theorem loop (hl : Linked m link) (k : Nat) (a : Nat)
    (hp : s.read .rsp = 8) (ha : (s.read .rax).toNat = a)
    (hk : 0 < k) (hb : a + k ≤ 10) (hx : (s.read .rdi).toNat < 128^k) :
    Done m link (3 * k + 1) (pc s 16) (a + groups k (s.read .rdi).toNat) := by
  induction k generalizing a s with
  | zero => omega
  | succ k ih =>
    rw [show 3 * (k + 1) + 1 = (3 * k + 1) + 3 by omega]
    apply iteration
    let u := shifted (added s)
    have sp : u.read .rsp = 8 := hp
    have ax : (u.read .rax).toNat = a + 1 := addNat ha (by omega)
    have di : (u.read .rdi).toNat = (s.read .rdi).toNat / 128 := shrNat _
    by_cases hv : (s.read .rdi).toNat < 128
    · rw [groups, ite_eq_left hv, ite_eq_left hv]
      apply finish (s := pc u 25) hl sp d25
      change ((u.read .rax).toNat % 2^32).toUInt64 = _
      rw [ax, Nat.mod_eq_of_lt (by omega)]
    · rw [groups, ite_eq_right hv, ite_eq_right hv, ← Nat.add_assoc, ← di]
      have pos : 0 < k := by
        cases k with
        | zero => simp at hx; omega
        | succ _ => omega
      apply ih (a + 1) sp ax pos (by omega)
      rw [di, Nat.div_lt_iff_lt_mul (by decide)]
      simpa only [pow_succ] using hx

private theorem native (hl : Linked m link) (hp : s.read .rsp = 8) :
    Done m link 32 (pc s 0) (groups 10 (s.read .rdi).toNat) := by
  apply enter (fuel := 29)
  by_cases hv : (s.read .rdi).toNat < 128
  · rw [groups, ite_eq_left hv, ite_eq_left hv]
    exact finish hl hp d32 rfl
  · rw [groups, ite_eq_right hv, ite_eq_right hv]
    apply prepend (t := pc (first s) 16) d11 (by decide) (by rfl) rfl
    have di : ((first s).read .rdi).toNat = (s.read .rdi).toNat / 128 := shrNat _
    rw [← di]
    apply loop (s := first s) hl 9 1 hp rfl (by decide) (by decide)
    rw [di]
    have := (s.read .rdi).isLt
    omega

open Silmaril.Machine.Ghidra.Varint.VexGhidra

public theorem length_agrees (x : UInt64) (s : State) (m : Memory) (link : Word)
    (entry : s.rip = 0) (arg : s.read .rdi = x.toBitVec) (sp : s.read .rsp = 8)
    (hl : Linked m link) :
    ∃ fs t, run lengthImage link 32 ⟨s, m⟩ = some (fs, t) ∧
      accesses fs = [⟨.load, 8, 8, false⟩] ∧
      t.core.rip = link ∧ t.core.read .rsp = 16 ∧ t.memory = m ∧
      eax t.core = measured x ∧
      runLength x m = .ok (eax t.core, t.memory) ∧
      Vex.runLength Fixture.vexLengthBlocks 12 x m = .ok (eax t.core, t.memory) := by
  have h := native hl sp
  rw [show pc s 0 = s by rw [← entry]; rfl, arg] at h
  obtain ⟨fs, t, hr, hacc, hip, hsp, hm, hy⟩ := h
  change eax t.core = measured x at hy
  refine ⟨fs, t, hr, hacc, hip, hsp, hm, hy, ?_⟩
  rw [hy, hm]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hag⟩ := length_checked_all_six_agree
  exact ⟨(hag x m).2.1, (hag x m).1⟩

end Silmaril.Proofs.Machine.X86.SqliteVarint
