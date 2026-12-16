module

public import Silmaril.Elf.Corpus.SqliteCallsABI.MachineIR.Defs

public section
namespace Silmaril.Proofs.Elf.Corpus.SqliteCallsABI

open Silmaril.Elf.Corpus.SqliteCallsABI
open Silmaril.Elf.Corpus.SqliteMutex.Unlock (atRip)
open Silmaril.X86 (Word)
open Silmaril.X86.Ext.Wire (Platform step)
open Silmaril.Machine.MachineIR
open Silmaril.SSA.SQLite.CallsABI

theorem machine_entry {platform : Platform} {a : State} {bias target caller : Word}
    (pc : a.cpu.core.rip = bias + enterAddress)
    (loaded : Loaded bias target (project a)) :
    let mid := redirect a (bias + pltAddress)
    SQLite.mutexEnter.op.eval a = .ok mid ∧
    Silmaril.X86.Str9FsXN.step a.legacy = some mid.legacy ∧
    step platform caller (project a) = .retired (project mid) ∧
    step platform caller (project mid) = .retired (project (redirect a target)) := by
  have bytes : a.memory.fetchBytes a.cpu.core.rip.toNat 5 = some SQLite.mutexEnter.bytes := by
    rw [pc]
    exact loaded.enter
  refine ⟨SQLite.mutexEnter_eval bias a pc, SQLite.mutexEnter_fetched bias a pc bytes, ?_, ?_⟩
  · have first := @Silmaril.Elf.Corpus.SqliteCallsABI.to_plt platform caller bias (project a)
      pc loaded.enter
    simpa only [project, redirect, atRip] using first
  · have last := @Silmaril.Elf.Corpus.SqliteCallsABI.to_target platform caller bias target
      (project (redirect a (bias + pltAddress))) rfl
      (by simpa only [project, redirect] using loaded.plt)
      (by simpa only [project, redirect] using loaded.slot)
    simpa only [project, redirect, atRip] using last

theorem monitor_summary {who : Nat} {w v : External.World} {a b : State} {e : External.Event}
    (nonNull : a.cpu.core.read .rdi ≠ 0#64)
    (ok : External.observe .lock who w a b = some (e, v)) :
    lockSummary who (a.cpu.core.read .rdi, ()) w = some ([e], (b.cpu.core.read .rax).setWidth 32, v) := by
  simp [External.observe, Option.bind_eq_some_iff] at ok
  obtain ⟨_, m, found, rc, next, take, rfl⟩ := ok
  simp [lockSummary, nonNull, found, rc, take]
  rfl

theorem machine_return {resolve : Word → Option External.Symbol} {hidden : Nat → Prop}
    {handle : Option Word} {w v : External.World} {a b : State} {who : Nat}
    {target : Word} {e : External.Event} (nonNull : a.cpu.core.read .rdi ≠ 0#64)
    (h : External.Lift resolve hidden handle w (redirect a target) b .lock who e v) :
    resolve target = some .lock ∧ w.actor handle = some who ∧
      External.returned (redirect a target) b ∧
      pthreadMutexEnter (lockModel who) (a.cpu.core.read .rdi) w [e] () v ∧
      ∀ pos, ¬ hidden pos → ¬ External.inSpan (a.cpu.core.read .rdi) 40 pos →
        b.memory.bytes.get? pos = a.memory.bytes.get? pos ∧
        ∀ mode, b.memory.permits mode pos = a.memory.permits mode pos := by
  obtain ⟨ret, binding, actor, ok⟩ := External.admit_spec h.1
  have seen := monitor_summary (a := redirect a target) nonNull ok
  refine ⟨binding, actor, ret, (enter_iff ..).2 ⟨(b.cpu.core.read .rax).setWidth 32, ?_⟩,
    h.2.2.2.2.2⟩
  change (lockModel who pthreadMutexLock).run _ _ _ _ _
  rw [show lockModel who pthreadMutexLock = Contract.ofSummary (lockSummary who) by simp [lockModel]]
  exact (ofSummary_run ..).2 seen

/-- Compose the nominal layout, native jump proofs and a completed external
call. The hypothesis about the provider is exactly MachineIR's Lift. -/
theorem nominal_enter {Id : Type} {x : Nominal.Location Id} {live : Id → Option Nominal.Block}
    {block : Nominal.Block} {platform : Platform} {bias target caller : Word}
    {resolve : Word → Option External.Symbol} {hidden : Nat → Prop}
    {handle : Option Word} {w v : External.World} {a b : State} {who : Nat}
    {e : External.Event}
    (root : x.within live block Nominal.Examples.sqliteMutexLayout.extent)
    (arg : a.cpu.core.read .rdi = (x.pointer block "sqlite3_mutex").bits)
    (pc : a.cpu.core.rip = bias + enterAddress)
    (loaded : Loaded bias target (project a))
    (helper : External.Lift resolve hidden handle w (redirect a target) b .lock who e v) :
    let mid := redirect a (bias + pltAddress)
    SQLite.mutexEnter.op.eval a = .ok mid ∧
    step platform caller (project a) = .retired (project mid) ∧
    step platform caller (project mid) = .retired (project (redirect a target)) ∧
    (x.member 0).within live block Nominal.Examples.mutexLayout.extent ∧
    ((Nominal.Examples.site.call (lockModel who)
      ((x.member 0).pointer block "pthread_mutex_t", ())).bind (fun _ => .ret ())) w [e] () v := by
  obtain ⟨op, _, first, last⟩ := machine_entry (platform := platform) (caller := caller) pc loaded
  have member := Nominal.member_within "pthread_mutex_t" root Nominal.Examples.mutex_layout.2
  have addr := member.2.2
  have same := (Nominal.Examples.first_field root).2
  have nonNull : a.cpu.core.read .rdi ≠ 0#64 := by
    intro zero
    have z : ((x.member 0).pointer block "pthread_mutex_t").bits = 0#64 :=
      (same.trans arg.symm).trans zero
    have bound := root.2.1
    rw [z] at addr
    change 0 = block.base + x.offset + 0 at addr
    omega
  have result := (machine_return nonNull helper).2.2.2.1
  rw [arg] at result
  refine ⟨op, first, last, member.1, ?_⟩
  rw [Nominal.Examples.first_field_call]
  exact result

end Silmaril.Proofs.Elf.Corpus.SqliteCallsABI
