module

public import Silmaril.Elf.Corpus.SqliteMaurer.Client.Defs
public import Silmaril.Proofs.Elf.Corpus.SqliteMaurer.Wrappers

@[expose] public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteMaurer.Client

open Silmaril.Elf.Corpus.SqliteMaurer
open Silmaril.Elf.Corpus.SqliteMaurer.Client
open Silmaril.Process Silmaril.Process.Mt
open Silmaril.Process.Mt.X86 (Core)
open Silmaril.X86 (State Word)
open Silmaril.X86.Ext

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private def guardOperand : Mem := Mem.ofReg .rbp none 0

def compared (c : Core) (tag : Silmaril.X86.Byte) : Core :=
  ⟨{ c.core with rip := 0x200004, flags := subFlagsN tag 1 }, c.xmm⟩

theorem guard {p : MaurerSqlite.Layout} {c : Core} {m : Memory} {tag : Silmaril.X86.Byte}
    (codeLoaded : code.LoadedIn m) (pc : c.core.rip = guardPC)
    (db : c.core.read .rbp = BitVec.ofNat 64 (p.address MaurerSqlite.lifecycle.start))
    (read : m.readBytes (p.address MaurerSqlite.lifecycle.start) 1 = some [tag]) :
    PlainStep (env p) c m (compared c tag) m := by
  have addr : (c.core.read .rbp).toNat = p.address MaurerSqlite.lifecycle.start := by
    rw [db, BitVec.toNat_ofNat]
    have hp := Memory.readWith_permitted read
    rw [Memory.Permitted, Memory.checkSpan_iff] at hp
    exact Nat.mod_eq_of_lt hp.1
  apply listed (r := code) (off := 0) (len := 4) (i := canonical (.cmpI8 (.mem guardOperand) 1))
  · rw [pc]; exact ⟨rfl, rfl⟩
  · exact codeLoaded
  · rw [pc]; rfl
  · rw [pc]; rfl
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · have operand : guardOperand.addr c.core (c.core.rip + 4) = c.core.read .rbp := by
      simp [guardOperand, Mem.addr, Mem.ofReg, Base.value]
    have value : readNarrow .b (.mem guardOperand) c.core m (c.core.rip + 4) = some tag := by
      change (loadN m (guardOperand.addr c.core (c.core.rip + 4)) 1).map (·.setWidth 8) = _
      rw [operand]
      unfold loadN
      rw [addr, read]
      simp [leValue]
    change retire (c.core.rip + 4)
      ((readNarrow .b (.mem guardOperand) c.core m (c.core.rip + 4)).map
        fun x => ({ c.core with flags := subFlagsN x 1 }, m)) = _
    rw [value, pc]
    rfl

theorem compared_zf (c : Core) (tag : Silmaril.X86.Byte) :
    (compared c tag).core.flags.zero = some (tag == 1) := by
  have eq : ∀ v : BitVec 8, (v - 1 == 0) = (v == 1) := by decide +kernel
  exact congrArg some (eq tag)

theorem branch {p : MaurerSqlite.Layout} {c : Core} {m : Memory} {b : Bool}
    (codeLoaded : code.LoadedIn m) (pc : c.core.rip = (Site.branch b).rip)
    (zf : c.core.flags.zero = some b) :
    PlainStep (env p) c m (atRip c (if b then Site.jumpBody.rip else Site.skipBody.rip)) m := by
  have eval : Cond.ne.eval c.core.flags = some (!b) := by
    change c.core.flags.zero.map not = _
    rw [zf]
    rfl
  apply listed (r := code) (off := 4) (len := 2) (i := canonical (.jcc8 .ne 5))
  · rw [pc]; exact ⟨rfl, rfl⟩
  · exact codeLoaded
  · rw [pc]; rfl
  · rw [pc]; rfl
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · change (match Cond.ne.eval c.core.flags with
      | none => Result.undefinedCondition .ne
      | some true => Result.ok { c.core with rip := c.core.rip + 2 + (5#8).signExtend 64 } m
      | some false => Result.ok { c.core with rip := c.core.rip + 2 } m) = _
    rw [eval, pc]
    cases b <;> rfl

private theorem jmp {p : MaurerSqlite.Layout} {c : Core} {m : Memory} {i : Nat}
    {disp : BitVec 32} {dest : Word} (codeLoaded : code.LoadedIn m)
    (ready : PlainAt (env p) c.core.rip)
    (pc : c.core.rip = BitVec.ofNat 64 code.base + BitVec.ofNat 64 i)
    (addr : c.core.rip.toNat = code.base + i)
    (fits : i + 5 ≤ code.bytes.length)
    (ordinary : ((code.bytes.drop i).take 2) ≠ X86.syscallBytes)
    (decode : X86.Str9FsXN.decode ((code.bytes.drop i).take 5) = some (canonical (.jmp disp), 5))
    (jump : c.core.rip + 5 + disp.signExtend 64 = dest) :
    PlainStep (env p) c m (atRip c dest) m := by
  apply listed ready codeLoaded pc addr fits (by decide) ordinary decode
  change Result.ok { c.core with rip := c.core.rip + 5 + disp.signExtend 64 } m = _
  rw [jump]

theorem jump_body {p : MaurerSqlite.Layout} {c : Core} {m : Memory}
    (codeLoaded : code.LoadedIn m) (pc : c.core.rip = Site.jumpBody.rip) :
    PlainStep (env p) c m (atRip c bodyTarget) m := by
  apply jmp (i := 6) (disp := 0x1f5) codeLoaded
  · rw [pc]; exact ⟨rfl, rfl⟩
  · rw [pc]; rfl
  · rw [pc]; rfl
  · decide
  · decide
  · decide +kernel
  · rw [pc]; decide +kernel

theorem jump_leave {p : MaurerSqlite.Layout} {c : Core} {m : Memory}
    (codeLoaded : code.LoadedIn m) (pc : c.core.rip = Site.jumpLeave.rip) :
    PlainStep (env p) c m (atRip c Site.leaveTest.rip) m := by
  apply jmp (i := 18) (disp := 0xffe0ff59) codeLoaded
  · rw [pc]; exact ⟨rfl, rfl⟩
  · rw [pc]; rfl
  · rw [pc]; rfl
  · decide
  · decide
  · decide +kernel
  · rw [pc]; decide +kernel

def skipped (c : Core) : Core :=
  ⟨{ c.core.write .rsp (c.core.read .rsp + 8) with
    rip := preparePC
    flags := AluOp.flagsN .add (c.core.read .rsp) 8 }, c.xmm⟩

theorem skip_body {p : MaurerSqlite.Layout} {c : Core} {m : Memory}
    (codeLoaded : code.LoadedIn m) (pc : c.core.rip = Site.skipBody.rip) :
    PlainStep (env p) c m (skipped c) m := by
  apply listed (r := code) (off := 11) (len := 4) (i := canonical (.aluI8 .q .add (.reg .rsp) 8))
  · rw [pc]; exact ⟨rfl, rfl⟩
  · exact codeLoaded
  · rw [pc]; rfl
  · rw [pc]; rfl
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · simp only [canonical, X86.Str9FsXN.exec, X86.Str9FsX.exec, X86.Str9Fs.exec,
      X86.Str9.exec, X86.Ext9.exec, X86.Ext8.exec, exec]
    rw [pc]
    rfl

def prepared (c : Core) : Core :=
  ⟨{ c.core.write .rdi (c.core.read .rbx) with rip := Site.jumpLeave.rip }, c.xmm⟩

theorem prepare {p : MaurerSqlite.Layout} {c : Core} {m : Memory}
    (codeLoaded : code.LoadedIn m) (pc : c.core.rip = Site.prepare.rip) :
    PlainStep (env p) c m (prepared c) m := by
  apply listed (r := code) (off := 15) (len := 3) (i := canonical (.mov .q (.reg .rdi) .rbx))
  · rw [pc]; exact ⟨rfl, rfl⟩
  · exact codeLoaded
  · rw [pc]; rfl
  · rw [pc]; rfl
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · simp only [canonical, X86.Str9FsXN.exec, X86.Str9FsX.exec, X86.Str9Fs.exec,
      X86.Str9.exec, X86.Ext9.exec, X86.Ext8.exec, exec]
    rw [pc]
    rfl

theorem idle {p : MaurerSqlite.Layout} {c : Core} {m : Memory}
    (codeLoaded : code.LoadedIn m) (pc : c.core.rip = Site.idle.rip) :
    PlainStep (env p) c m c m := by
  have same : atRip c Site.idle.rip = c := by cases c; cases ‹State›; simp_all [atRip]
  suffices PlainStep (env p) c m (atRip c Site.idle.rip) m by rwa [same] at this
  apply listed (r := code) (off := 23) (len := 2) (i := canonical (.jmp8 0xfe))
  · rw [pc]; exact ⟨rfl, rfl⟩
  · exact codeLoaded
  · rw [pc]; rfl
  · rw [pc]; rfl
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · change Result.ok { c.core with rip := c.core.rip + 2 + (0xfe#8).signExtend 64 } m = _
    have fixed : c.core.rip + 2 + (0xfe#8).signExtend 64 = Site.idle.rip := by
      rw [pc]
      decide +kernel
    rw [fixed]

end Silmaril.Proofs.Elf.Corpus.SqliteMaurer.Client
