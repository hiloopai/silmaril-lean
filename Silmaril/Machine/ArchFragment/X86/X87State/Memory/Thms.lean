module

public import Silmaril.Machine.ArchFragment.X86.X87State.Memory.Concrete
public import Silmaril.Machine.ArchFragment.X86.X87State.Pure.Thms
public import Silmaril.Machine.MemInterface.Logged.Thms
import Silmaril.Proofs.Machine.ArchFragment.X86.X87State.Memory.Execution
import Silmaril.Proofs.Machine.ArchFragment.X86.X87State.Memory.Trace

/-! # Commuting local, free, handled and concrete x87 execution -/

public section

namespace Silmaril.Machine.ArchFragment.X87State

open Silmaril.X86 (Word Byte)
open Silmaril.X86.Features (FeatureSet MState Extension)
open Silmaril.X86.Features.Fpu
open MemInterface V2.Free V2.X86 V2.MonadImpl Logged.Regions

@[simp] theorem free_local (p : PureOp) (s : State) (g : Access) :
    (Op.localOp p).free s g = .ret (p.eval s) := rfl

variable {M : Type → Type} [Monad M] [MonadInterface x86Interface M]

@[simp] theorem evalM_local (p : PureOp) (s : State) (g : Access) :
    (Op.localOp p).evalM (M := M) s g = pure (p.eval s) := rfl

/-- Only the composition law needs lawful bind. -/
theorem evalM_bind [LawfulMonad M] {A : Type} (i : Op) (s : State) (g : Access)
    (k : Outcome → FreeI x86Interface A) :
    ((i.free s g) >>= k).interp (M := M) = (i.evalM s g >>= fun r => (k r).interp) :=
  FreeI.interp_bind _ k

theorem region_local (p : PureOp) (s : State) (g : Access) :
    (Op.localOp p).region s g = .ret (terminal s (p.eval s)) := rfl

/-- The actual command and typed reply, including an abort. Holds and other
no-access plans contribute no exchanges. -/
theorem whole_trace (H : V2.StepCat.StepModel x86Interface) (s : H.State)
    (t : Transfer) (a : Word) :
    (Supported.run (Logged.instrument H) (t.lower .whole a) (s, [])).2.2 =
      (t.command a).toList.map (fun c => ⟨c, (H.step s c).1⟩) :=
  Proofs.Machine.ArchFragment.X86.X87State.Memory.whole_trace H s t a

/-- Successful replies concatenate in increasing address order before decoding. -/
theorem cut_read_ok (a : Word) (size : Nat) (k : Nat → Outcome) (g : Access) (n : Nat)
    (h : g.splitAt a size = some n)
    (lo : V2.ReadResult n 0) (hi : V2.ReadResult (size - n) 0) :
    Branch ((Transfer.read size k).lower g a)
      [⟨readCmd a n, .ok lo⟩, ⟨readCmd (a + BitVec.ofNat 64 n) (size - n), .ok hi⟩]
      (k (ofLe (Bridge.readResultToBytes n lo ++ Bridge.readResultToBytes (size - n) hi))) := by
  simp only [Transfer.lower, h]
  exact .reply (.reply (.ret _))

/-- A possible typed branch. Realizability depends on the handler. -/
theorem cut_write_abort (a : Word) (bs : List Byte) (o : Outcome) (g : Access) (n : Nat)
    (h : g.splitAt a bs.length = some n) :
    Branch ((Transfer.write bs o).lower g a)
      [⟨writeCmd a (bs.take n), .ok ()⟩,
       ⟨writeCmd (a + BitVec.ofNat 64 n) (bs.drop n), .error ()⟩] dataFault := by
  simp only [Transfer.lower, h]
  exact .reply (.reply (.ret _))

/-- Two handler steps suffice. Even effects of the failing step survive. -/
theorem cut_write_fault (H : V2.StepCat.StepModel x86Interface) (s t u : H.State)
    (a : Silmaril.X86.Word) (bs : List Silmaril.X86.Byte) (o : Outcome) (g : Access) (n : Nat)
    (h : g.splitAt a bs.length = some n)
    (lo : H.step s (writeCmd a (bs.take n)) = (.ok (), t))
    (hi : H.step t (writeCmd (a + BitVec.ofNat 64 n) (bs.drop n)) = (.error (), u)) :
    Supported.run (Logged.instrument H) ((Transfer.write bs o).lower g a) (s, []) =
      (dataFault, u, [⟨writeCmd a (bs.take n), .ok ()⟩,
        ⟨writeCmd (a + BitVec.ofNat 64 n) (bs.drop n), .error ()⟩]) :=
  Proofs.Machine.ArchFragment.X86.X87State.Memory.cut_write_fault H s t u a bs o g n h lo hi

/-- Any memory change comes from a successful write and stays within its span. -/
theorem whole_frame (t : Transfer) (a : Word) (mem : Silmaril.Process.Memory) :
    let r := Supported.run (Logged.instrument process) (t.lower .whole a) (mem, [])
    r.2.1 = mem ∨ ∃ bs, t = .write bs r.1 ∧ mem.writeBytes a.toNat bs = some r.2.1 ∧
      mem.WritesOnly r.2.1 a.toNat bs.length :=
  Proofs.Machine.ArchFragment.X86.X87State.Memory.whole_frame t a mem

variable (cpu : Silmaril.X86.Features.State) (len : Nat) (mem : Silmaril.Process.Memory)

/-- The complete extension outcome after erasing only the operand log. -/
theorem decoded_exec (i : Decoded) :
    (i.run cpu len mem).1 = exec i.instr len cpu mem :=
  Proofs.Machine.ArchFragment.X86.X87State.Memory.decoded_exec cpu len mem i

theorem decoded_local_log (i : PureOp) : ((Decoded.localOp i).run cpu len mem).2 = [] := rfl

theorem decoded_memory_log (i : MemOp) (m : Silmaril.X86.Ext.Mem) :
    ((Decoded.memory i m).run cpu len mem).2 =
      ((i.plan (project cpu.x87)).command (m.addr cpu.core (cpu.rip + BitVec.ofNat 64 len))).toList.map
        (fun c => ⟨c, (processStep mem c).1⟩) :=
  whole_trace process mem _ _

/-- All other CPU fields agree with ordinary RIP advancement. -/
theorem retire_frame (t : State) :
    project ((install cpu t).advance len).x87 = t ∧
    ((install cpu t).advance len).setX87 cpu.x87 = cpu.advance len :=
  ⟨project_install t cpu, rfl⟩

theorem disabled (i : Decoded) (F : FeatureSet) (s : MState) (h : F.has .x87 = false) :
    i.step F len s = (.featureUD .x87, []) := by simp [Decoded.step, h]

/-- Applies to decoded, executable bytes. Disabled x87 precedes any operand traffic. -/
theorem step_eq (i : Decoded) {F : FeatureSet} {exts : List Extension} {exit : Word} {s : MState}
    (hd : Extension.PairwiseDisjoint exts) (he : ext ∈ exts)
    (hdec : decode (Silmaril.X86.fetchWindow s.memory Silmaril.X86.maxInstrLength
      s.state.core.rip.toNat) = some (i.instr, len))
    (hperm : s.memory.Permitted .execute s.state.core.rip.toNat len) :
    (i.step F len s).1 = Silmaril.X86.Features.step F exts exit s :=
  Proofs.Machine.ArchFragment.X86.X87State.Memory.step_eq len i hd he hdec hperm

end Silmaril.Machine.ArchFragment.X87State
