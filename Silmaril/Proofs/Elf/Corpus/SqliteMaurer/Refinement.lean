module

public import Silmaril.Proofs.Elf.Corpus.SqliteMaurer.Cache
public import Silmaril.Proofs.Elf.Corpus.SqliteMaurer.Process
public import Silmaril.Proofs.Elf.Corpus.SqliteMaurer.Wrappers

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteMaurer

open Silmaril.Elf.Corpus.SqliteMaurer
open Silmaril.Elf.Corpus.SqliteMutex
open Silmaril.Process Silmaril.Process.Mt
open Silmaril.Process.Mt.X86 (Core Env)
open Silmaril.X86 (State Word)

private theorem append {X : Env Unit} {c d e : Core} {m n l : Memory} {p q : List Word}
    (head : Retires X p c m d n) (tail : Retires X q d n e l) :
    Retires X (p ++ q) c m e l := by
  induction head with
  | nil => exact tail
  | cons h _ ih => exact .cons h (ih tail)

theorem wrapper_tail {X : Env Unit} {c : Core} {m : Memory} {target : Word} (w : Wrapper)
    (ready : ∀ pc ∈ w.tailPCs, PlainAt X pc) (code : Loaded m) (pc : c.core.rip = w.pc 0)
    (nonnull : c.core.read .rdi ≠ 0) (binding : w.Bound m target) :
    ∃ dest, Retires X w.tailPCs c m dest m ∧ dest.core.rip = target ∧
      dest.core.regs = c.core.regs ∧ dest.core.fsBase = c.core.fsBase ∧ dest.xmm = c.xmm := by
  cases w with
  | enter =>
    exact wrapper_dispatch .enter (fun a h => ready a (by simpa [Wrapper.tailPCs] using h))
      code.enter pc nonnull binding
  | leave =>
    obtain ⟨callback, run, rip, regs, fs, xmm⟩ :=
      wrapper_dispatch .leave (fun a h => ready a (List.mem_append_left _ h))
        code.leave pc nonnull binding.1
    have tail := unlock_tail (ready _ (by simp [Wrapper.tailPCs])) (ready _ (by simp [Wrapper.tailPCs]))
      code rip binding.2
    exact ⟨atRip callback target, append run tail, rfl, regs, fs, xmm⟩

theorem mutex_refines {X : Env Unit} {C : Config} {t : Nat} {r : TRec Core} {c : Core}
    {ra target : Word} (w : Wrapper) (live : C.Live (X86.mtX X))
    (present : C.th t = some r) (running : r.st = .run c)
    (ready : ∀ pc ∈ w.tailPCs, PlainAt X pc) (code : Loaded C.ms) (pc : c.core.rip = w.pc 0)
    (nonnull : c.core.read .rdi ≠ 0) (stack : stackReturn c C.ms ra)
    (binding : w.Bound C.ms target)
    (installed : X.prims.find? (·.1 == target) = some (target, w.prim.id))
    (enabled : w.enabled t (c.core.read .rdi) C.ps) :
    ∃ dest, Retires X w.tailPCs c C.ms dest C.ms ∧ dest.core.rip = target ∧
      BoundPrimitive X w.prim dest C.ms ra ∧
      MtReach (X86.mtX X) sc Prim.table MaurerSqlite.base C (resume C t r dest C.ms) ∧
      MtStep (X86.mtX X) sc Prim.table MaurerSqlite.base (resume C t r dest C.ms)
        { resume C t r (X86.primK dest ra 0) C.ms with
          ps := ⟨upd C.ps.locks (c.core.read .rdi).toNat (w.ownerAfter t)⟩ } ∧
      (X86.primK dest ra 0).core.rip = ra ∧
      (X86.primK dest ra 0).core.read .rsp = c.core.read .rsp + 8 ∧
      MaurerSqlite.mutexCall w.prim (c.core.read .rdi) =
        .prim w.prim (fun _ => [c.core.read .rdi]) (· == 0) := by
  have readEq {d e : Core} (h : d.core.regs = e.core.regs) (reg : Silmaril.X86.Reg) :
      d.core.read reg = e.core.read reg := congrFun h reg
  obtain ⟨dest, exec, rip, regs, _, _⟩ := wrapper_tail w ready code pc nonnull binding
  have stack' : stackReturn dest C.ms ra := by
    change C.ms.readBytes (dest.core.read .rsp).toNat 8 = _
    rwa [readEq regs .rsp]
  have prim := bound_primitive (rip.symm ▸ installed) stack'
  have hthread : (resume C t r dest C.ms).th t = some { r with st := .run dest } :=
    by simp [resume, setTh, upd]
  have can : w.enabled t (dest.core.read .rdi) (resume C t r dest C.ms).ps := by
    rw [readEq regs .rdi]
    exact enabled
  have stepped := commit (C := resume C t r dest C.ms) w live hthread rfl prim can
  have same (s : Core) : resume (resume C t r dest C.ms) t { r with st := .run dest } s C.ms =
      resume C t r s C.ms := by
    unfold resume
    congr 1
    funext u
    by_cases e : u = t <;> simp [setTh, upd, e]
  have abi := primK_ret dest ra 0
  refine ⟨dest, exec, rip, prim, retires_reach live present running exec, ?_, abi.1, abi.2.1.trans ?_, MaurerSqlite.mutex_nonnull _ nonnull⟩
  · change MtStep (X86.mtX X) sc Prim.table MaurerSqlite.base (resume C t r dest C.ms)
      { resume (resume C t r dest C.ms) t { r with st := .run dest } (X86.primK dest ra 0) C.ms with
        ps := ⟨upd C.ps.locks (dest.core.read .rdi).toNat (w.ownerAfter t)⟩ } at stepped
    rw [same, readEq regs .rdi] at stepped
    exact stepped
  · rw [readEq regs .rsp]

theorem wrapper_null_refines {X : Env Unit} {c : Core} {m : Memory} {ra : Word} (w : Wrapper)
    {s : MaurerSqlite.ThreadState} {next : Bool → MaurerPGA.Thread MaurerSqlite.size Unit} {t : Nat}
    (head : MaurerPGA.head s.cursor = .action (MaurerSqlite.mutexCall w.prim 0) next)
    (ready : ∀ pc ∈ w.returnPCs, PlainAt X pc) (code : w.code.LoadedIn m)
    (pc : c.core.rip = w.pc 0) (null : c.core.read .rdi = 0) (stack : stackReturn c m ra) :
    ∃ fin, Retires X w.returnPCs c m fin m ∧
      fin.core.rip = ra ∧ fin.core.read .rsp = c.core.read .rsp + 8 ∧
      (MaurerPGA.isa MaurerSqlite.size Unit).step t s m ()
        (.step (s.resume next true) (some []) m) := by
  obtain ⟨fin, steps, rip, rsp⟩ := wrapper_null w ready code pc null stack
  refine ⟨fin, steps, rip, rsp, ?_⟩
  simp only [MaurerPGA.isa, head, MaurerSqlite.mutex_null]
  rfl

end Silmaril.Proofs.Elf.Corpus.SqliteMaurer
