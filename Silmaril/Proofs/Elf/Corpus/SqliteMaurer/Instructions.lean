module

public import Silmaril.Elf.Corpus.SqliteMaurer.Defs
public import Silmaril.X86.Str9FsXN.Thms

@[expose] public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteMaurer

open Silmaril.Elf.Corpus.SqliteMaurer
open Silmaril.Process Silmaril.Process.Mt
open Silmaril.Process.Mt.X86 (Core Env)
open Silmaril.X86 (State Word MState Byte popWord)
open Silmaril.X86.Ext
open Silmaril.X86.Decompile (Region)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem listed {X : Env Unit} {c : Core} {m : Memory} {r : Silmaril.X86.Decompile.Region} {off len : Nat}
    {i : X86.Str9FsXN.Instr} {next : State} {out : Memory}
    (ready : PlainAt X c.core.rip) (code : r.LoadedIn m)
    (pc : c.core.rip = BitVec.ofNat 64 r.base + BitVec.ofNat 64 off)
    (addr : c.core.rip.toNat = r.base + off)
    (fits : off + len ≤ r.bytes.length) (positive : 0 < len)
    (ordinary : ((r.bytes.drop off).take (min len 2)) ≠ X86.syscallBytes.take (min len 2))
    (decode : X86.Str9FsXN.decode ((r.bytes.drop off).take len) = some (i, len))
    (executes : X86.Str9FsXN.exec i c.core m len = .ok next out) :
    PlainStep X c m ⟨next, c.xmm⟩ out := by
  have loaded : X86.Ext.Loaded m (BitVec.ofNat 64 r.base) r.bytes := by
    have h := code 0 r.bytes.length (by omega)
    have hbase : (BitVec.ofNat 64 r.base).toNat = r.base := by
      have hp := Memory.readWith_permitted h
      rw [Memory.Permitted, Memory.checkSpan_iff] at hp
      simp only [BitVec.toNat_ofNat]
      apply Nat.mod_eq_of_lt
      have : 0 < r.bytes.length := by omega
      have hlimit := hp.2.1
      change r.base + 0 + r.bytes.length ≤ 2 ^ 64 at hlimit
      omega
    simpa [X86.Ext.Loaded, hbase] using h
  have hstep := X86.Str9FsXN.step_of_listed (x := ⟨⟨c.core, m⟩, c.xmm⟩)
    loaded pc fits decode executes
  have hsys : m.fetchBytes c.core.rip.toNat 2 ≠ some X86.syscallBytes := by
    intro h
    have hf := readWith_sub h (offset := 0) (len := min len 2) (by omega) (by omega)
    change m.fetchBytes (c.core.rip.toNat + 0) (min len 2) = _ at hf
    rw [addr, Nat.add_zero, code off (min len 2) (by omega)] at hf
    exact ordinary (Option.some.inj hf)
  intro t o
  change Silmaril.Process.Mt.X86.step X t c m () o ↔ _
  simp only [Silmaril.Process.Mt.X86.step, ready.1, ready.2, ite_eq_right hsys, hstep]
  rfl

def tested (c : Core) (dest : Word) : Core :=
  ⟨{ c.core with flags := logicFlagsN (c.core.read .rdi), rip := dest }, c.xmm⟩

def returned (c : Core) (ra : Word) : Core :=
  ⟨{ c.core.write .rsp (c.core.read .rsp + 8) with rip := ra }, c.xmm⟩

theorem ret_exec {c : Core} {m : Memory} {ra : Word} (stack : stackReturn c m ra) :
    exec .ret c.core m 1 = .ok (returned c ra).core m := by
  change (match popWord c.core m with
    | none => Result.dataFault
    | some (dest, next) => Result.ok { next with rip := dest } m) = _
  rw [X86.popWord_of_readBytes stack]
  rfl

def indJump (d : BitVec 32) : X86.Str9FsXN.Instr :=
  .base (.base (.str9 (.ext9 (.new (.jmpInd (.mem (Mem.ofRip d)))))))

theorem indirect_exec {c : Core} {m : Memory} {target slot : Word} {d : BitVec 32}
    (addr : c.core.rip + 6 + 0 + d.signExtend 64 = slot)
    (bound : loadN m slot 8 = some target) :
    X86.Str9FsXN.exec (indJump d) c.core m 6 = .ok (atRip c target).core m := by
  have read : readRM .q (.mem (Mem.ofRip d)) c.core m (c.core.rip + 6) = some target := by
    change (loadN m (c.core.rip + 6 + 0 + d.signExtend 64) 8).map (·.setWidth 64) = _
    rw [addr, bound]
    simp
  change (match readRM .q (.mem (Mem.ofRip d)) c.core m (c.core.rip + 6) with
    | none => Result.dataFault
    | some v => Result.ok { c.core with rip := v } m) = _
  rw [read]
  rfl

def canonical (i : Instr) : X86.Str9FsXN.Instr :=
  .base (.base (.str9 (.ext9 (.ext8 (.base i)))))

theorem test_exec {c : Core} {m : Memory} {dest : Word} (next : c.core.rip + 3 = dest) :
    X86.Str9FsXN.exec (canonical (.test .q (.reg .rdi) .rdi)) c.core m 3 =
      .ok (tested c dest).core m := by
  change Result.ok { c.core with
    flags := logicFlagsN (c.core.read .rdi &&& c.core.read .rdi)
    rip := c.core.rip + 3 } m = _
  rw [BitVec.and_self, next]
  rfl

theorem branch_exec {c : Core} {m : Memory} {a b dest : Word}
    (fall : a + 2 = b) (jump : a + 2 + 0x0b = dest) :
    X86.Str9FsXN.exec (canonical (.jcc8 .e 0x0b)) (tested c a).core m 2 =
      .ok (tested c (if c.core.read .rdi = 0 then dest else b)).core m := by
  have cond : Cond.e.eval (tested c a).core.flags = some (c.core.read .rdi == 0) := rfl
  change (match Cond.e.eval (tested c a).core.flags with
    | none => Result.undefinedCondition .e
    | some true => Result.ok { (tested c a).core with rip := a + 2 + 0x0b } m
    | some false => Result.ok { (tested c a).core with rip := a + 2 } m) = _
  rw [cond, jump, fall]
  by_cases h : c.core.read .rdi = 0
  · have flag : (c.core.read .rdi == 0) = true := beq_iff_eq.mpr h
    rw [flag]
    simp [h, tested]
  · rw [beq_eq_false_iff_ne.mpr h, ite_eq_right h]
    rfl

end Silmaril.Proofs.Elf.Corpus.SqliteMaurer
