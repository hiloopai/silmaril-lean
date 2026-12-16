module

public import Silmaril.Elf.Corpus.SqliteCallsABI.MachineIR.Defs
import Silmaril.Proofs.Elf.Corpus.SqliteCallsABI.MachineIR

/-! # Connect MachineIR, the pinned ELF, and the SSA lock event -/

public section
namespace Silmaril.Elf.Corpus.SqliteCallsABI

open Silmaril.X86 (Word)
open Silmaril.X86.Ext.Wire (Platform step)
open Silmaril.Machine.MachineIR
open Silmaril.SSA.SQLite.CallsABI

theorem machine_row :
    SQLite.mutexEnter.bytes = enterBytes ∧ (pltAddress, External.Symbol.lock) ∈ External.plt ∧
      pthreadMutexLock.target = .foreign External.Symbol.lock.linkName := by decide +kernel

/-- Inline the completed-lock summary into a caller with an arbitrary continuation. -/
theorem inline_lock {R : Type} (who : Nat) (p : Word)
    (k : BitVec 32 → Silmaril.SSA.SQLite.CallsABI.Rel External.World External.Event R) :
    (lockSite.call (lockModel who) (p, ())).bind k =
      inlineSummary (lockSummary who) (p, ()) k :=
  inline_call lockSite (lockModel who) (p, ()) (lockSummary who) k (by simp [lockSite, lockModel])

/-- The certified MachineIR operation, open x86 step and wire step reach the same PLT entry.
The wire machine then reads the GOT and reaches the installed address. -/
theorem machine_entry {platform : Platform} {a : State} {bias target caller : Word}
    (pc : a.cpu.core.rip = bias + enterAddress)
    (loaded : Loaded bias target (project a)) :
    let mid := redirect a (bias + pltAddress)
    SQLite.mutexEnter.op.eval a = .ok mid ∧
    Silmaril.X86.Str9FsXN.step a.legacy = some mid.legacy ∧
    step platform caller (project a) = .retired (project mid) ∧
    step platform caller (project mid) = .retired (project (redirect a target)) :=
  Proofs.Elf.Corpus.SqliteCallsABI.machine_entry pc loaded

/-- The existing completed-call monitor computes exactly the reply and updated world in the summary. -/
theorem monitor_summary {who : Nat} {w v : External.World} {a b : State} {e : External.Event}
    (nonNull : a.cpu.core.read .rdi ≠ 0#64)
    (ok : External.observe .lock who w a b = some (e, v)) :
    lockSummary who (a.cpu.core.read .rdi, ()) w = some ([e], (b.cpu.core.read .rax).setWidth 32, v) :=
  Proofs.Elf.Corpus.SqliteCallsABI.monitor_summary nonNull ok

/-- An admitted successful helper return gives the SSA wrapper event and concrete
byte and permission frames outside the mutex and the separately justified private footprint. -/
theorem machine_return {resolve : Word → Option External.Symbol} {hidden : Nat → Prop}
    {handle : Option Word} {w v : External.World} {a b : State} {who : Nat}
    {target : Word} {e : External.Event} (nonNull : a.cpu.core.read .rdi ≠ 0#64)
    (h : External.Lift resolve hidden handle w (redirect a target) b .lock who e v) :
    resolve target = some .lock ∧ w.actor handle = some who ∧
      External.returned (redirect a target) b ∧
      pthreadMutexEnter (lockModel who) (a.cpu.core.read .rdi) w [e] () v ∧
      ∀ pos, ¬ hidden pos → ¬ External.inSpan (a.cpu.core.read .rdi) 40 pos →
        b.memory.bytes.get? pos = a.memory.bytes.get? pos ∧
        ∀ mode, b.memory.permits mode pos = a.memory.permits mode pos :=
  Proofs.Elf.Corpus.SqliteCallsABI.machine_return nonNull h

/-- Successful acquisition is inhabited. Another actor cannot acquire
the same nonrecursive mutex from the resulting world. -/
theorem sample_acquisition :
    let w : External.World := { locks := fun _ => some { name := 1, recursive := false } }
    let r := lockSummary 0 (8192#64, ()) w
    (r.map fun (events, _, _) => events) = some [.acquire 1] ∧
      (r.bind fun (_, _, next) => lockSummary 2 (8192#64, ()) next).isNone :=
  by decide +kernel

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
      ((x.member 0).pointer block "pthread_mutex_t", ())).bind (fun _ => .ret ())) w [e] () v :=
  Proofs.Elf.Corpus.SqliteCallsABI.nominal_enter root arg pc loaded helper

end Silmaril.Elf.Corpus.SqliteCallsABI
