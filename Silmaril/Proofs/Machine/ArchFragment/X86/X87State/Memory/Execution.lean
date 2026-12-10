module

public import Silmaril.Machine.ArchFragment.X86.X87State.Memory.Concrete
public import Silmaril.Machine.ArchFragment.X86.X87State.Pure.Thms
public import Silmaril.Machine.MemInterface.Logged.Thms

/-! # Erasing the Sail operand trace at whole-range granularity -/

public section

namespace Silmaril.Proofs.Machine.ArchFragment.X86.X87State.Memory

open Silmaril.Machine.ArchFragment.X87State
open Silmaril.Machine.MemInterface
open V2.X86 V2.X86.Bridge V2.Free Supported
open Silmaril.X86 (Word Byte)
open Silmaril.X86.Features.Fpu
open Silmaril.Process (Memory)

private theorem bytes_back {n : Nat} (bs : List Byte) (h : bs.length = n) :
    readResultToBytes n (bytesToReadResult bs h) = bs := by
  subst n
  exact List.ofFn_get bs

private def bulk (t : Transfer) (a : Nat) (mem : Memory) : Outcome × Memory :=
  match t with
  | .done o => (o, mem)
  | .read n k =>
    match (mem.readBytes a n).map ofLe with
    | none => (dataFault, mem)
    | some v => (k v, mem)
  | .write bs k =>
    match mem.writeBytes a bs with
    | none => (dataFault, mem)
    | some m => (k, m)

private theorem run_request (c : x86Interface.Cmd) (k : x86Interface.Reply c → Tree) (mem : Memory) :
    run process (.request c k) mem =
      run process (k (processStep mem c).1) (processStep mem c).2 := rfl

private theorem run_bulk (t : Transfer) (a : Word) (mem : Memory) :
    run process (t.lower .whole a) mem = bulk t a.toNat mem := by
  cases t with
  | done => rfl
  | read n k =>
    simp only [Transfer.lower, Access.splitAt, readRange, bulk]
    erw [run_request]
    simp only [readCmd, processStep, show (readAcc == readAcc) = true from rfl, ↓reduceIte]
    cases h : mem.readBytes a.toNat n with
    | none => erw [h]; rfl
    | some bs =>
      have hl := Silmaril.Process.Memory.readWith_length h
      erw [h]
      simp only [hl, ↓reduceDIte, bytes_back]
      rfl
  | write bs k =>
    have hb : dataToBytes bs.length (bytesToReadResult bs rfl).bytes = bs := bytes_back bs rfl
    simp only [Transfer.lower, Access.splitAt, writeRange, bulk]
    erw [run_request]
    simp only [writeCmd, processStep, show (writeAcc == writeAcc) = true from rfl, ↓reduceIte, hb]
    cases h : mem.writeBytes a.toNat bs <;> erw [h] <;> rfl

/-- Any memory change comes from a successful write and stays within its span. -/
theorem whole_frame (t : Transfer) (a : Word) (mem : Silmaril.Process.Memory) :
    let r := Supported.run (Logged.instrument process) (t.lower .whole a) (mem, [])
    r.2.1 = mem ∨ ∃ bs, t = .write bs r.1 ∧ mem.writeBytes a.toNat bs = some r.2.1 ∧
      mem.WritesOnly r.2.1 a.toNat bs.length := by
  intro r
  have hr : (r.1, r.2.1) = bulk t a.toNat mem :=
    (Logged.run_erase process (t.lower .whole a) mem []).trans (run_bulk t a mem)
  have ho := congrArg Prod.fst hr
  have hm := congrArg Prod.snd hr
  change r.1 = _ at ho
  change r.2.1 = _ at hm
  rw [ho, hm]
  cases t with
  | done => exact .inl rfl
  | read n k =>
    simp only [bulk]
    cases (mem.readBytes a.toNat n).map ofLe <;> exact .inl rfl
  | write bs k =>
    simp only [bulk]
    cases h : mem.writeBytes a.toNat bs with
    | none => exact .inl rfl
    | some m => exact .inr ⟨bs, rfl, h, Silmaril.Process.Memory.writeBytes_writesOnly h⟩

variable (cpu : Silmaril.X86.Features.State) (len : Nat) (mem : Memory) (m : Silmaril.X86.Ext.Mem)

private def finish (r : Outcome × Memory) := commit cpu len r.2 r.1

private theorem store_eq (f : FFmt) (p : Bool) :
    finish cpu len (bulk (planStore cpu.x87 f p) (addr cpu len m) mem) =
      storeFloat cpu len mem f m p := by
  simp only [planStore, storeFloat, floatImage]
  generalize (if X87Ops.empty cpu.x87 0 then _ else _) = r
  cases dispose cpu.x87 (effective cpu.x87 r.exc r.tiny) true <;>
    simp only [bulk, store, finish, commit, install, rebuild_project, retireX]
  cases mem.writeBytes (addr cpu len m) (toLe f.bytes r.bits) <;>
    simp only [dataFault, rebuild_project]

private theorem plan_eq (i : MemOp) :
    finish cpu len (bulk (i.plan (project cpu.x87)) (addr cpu len m) mem) =
      exec (i.instr m) len cpu mem := by
  have hw : (i.instr m).waits = i.waits := by cases i <;> rfl
  simp only [MemOp.plan, rebuild_project, exec, hw]
  split
  · rfl
  cases i with
  | fst f => exact store_eq cpu len mem m f.toF false
  | fstp f => exact store_eq cpu len mem m f true
  | fnstenv | fnsave => rfl
  | fld f =>
    simp only [MemOp.instr, execBody, bulk, load, finish]
    cases (mem.readBytes (addr cpu len m) f.bytes).map ofLe with
    | none => rfl
    | some v =>
      simp only [loadFloat]
      cases ofMem f v
      exact push_eq ..
  | fldcw | fldenv | frstor | fnstcw | fnstsw =>
    simp only [MemOp.instr, execBody, bulk, load, store, finish]
    split <;> rename_i he <;> simp only [he, dataFault, commit, install, restore, Bool.false_eq_true,
      ↓reduceIte, rebuild_project, retireX]

theorem decoded_exec (i : Decoded) :
    (i.run cpu len mem).1 = exec i.instr len cpu mem := by
  change finish cpu len (Prod.map id Prod.fst
    (run (Logged.instrument process) (i.tree cpu len) (mem, []))) = _
  erw [Logged.run_erase process]
  cases i with
  | localOp p => exact pure_exec cpu len mem p
  | memory op operand =>
    simp only [Decoded.tree, Decoded.resolve, Op.free, run_bulk]
    exact plan_eq cpu len mem operand op

private theorem requires_x87 (i : Decoded) : ext.requires i.instr = [.x87] := by
  cases i with
  | localOp p => cases p <;> rfl
  | memory op _ => cases op <;> rfl

open Silmaril.X86.Features (FeatureSet MState Extension extStep)

theorem step_eq (i : Decoded) {F : FeatureSet} {exts : List Extension} {exit : Word} {s : MState}
    (hd : Extension.PairwiseDisjoint exts) (he : ext ∈ exts)
    (hdec : decode (Silmaril.X86.fetchWindow s.memory Silmaril.X86.maxInstrLength
      s.state.core.rip.toNat) = some (i.instr, len))
    (hperm : s.memory.Permitted .execute s.state.core.rip.toNat len) :
    (i.step F len s).1 = Silmaril.X86.Features.step F exts exit s := by
  rw [step_ext hd he hdec hperm]
  unfold extStep Decoded.step
  rw [requires_x87]
  by_cases hx : F.has .x87
  · simp only [FeatureSet.missing, hx, ↓reduceIte]
    rw [ext_exec, ← decoded_exec]
    generalize i.run s.state len s.memory = r
    rcases r with ⟨_ | _ | _, log⟩ <;> rfl
  · simp [FeatureSet.missing, hx]

end Silmaril.Proofs.Machine.ArchFragment.X86.X87State.Memory
