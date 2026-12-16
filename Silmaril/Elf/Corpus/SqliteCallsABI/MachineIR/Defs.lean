module

public import Silmaril.Elf.Corpus.SqliteCallsABI.Thms
public import Silmaril.X86.ABI.SQLite.CallsABI.Mutex
public import Silmaril.Machine.MachineIR.SQLite
public import Silmaril.Machine.MachineIR.External.Thms

/-! Interpret the existing MachineIR mutex protocol as a typed call summary. -/

@[expose] public section
namespace Silmaril.Elf.Corpus.SqliteCallsABI

open Silmaril.SSA.SQLite.CallsABI
open Silmaril.Machine.MachineIR
open Silmaril.X86 (Word MState)

/-- Integer state and memory observed by the native wire semantics. -/
def project (a : State) : MState := ⟨a.cpu.core, a.memory⟩

def redirect (a : State) (pc : Word) : State :=
  { a with cpu := { a.cpu with core := { a.cpu.core with rip := pc } } }

/-- Successful linearized calls only. The existing protocol checks
contention and recursive ownership and generates the observable event. -/
def lockSummary (who : Nat) : Summary pthreadMutexLock.sig External.World External.Event :=
  fun (args : Word × Unit) w => do
    let p := args.1
    guard (p != 0)
    let mutex ← w.locks p
    let (event, next) ← mutex.take who
    return ([event], 0#32, { w with locks := Silmaril.Machine.RegisterFile.write w.locks p (some next) })

def lockModel (who : Nat) : Model External.World External.Event := fun d =>
  if h : pthreadMutexLock = d then h ▸ Contract.ofSummary (lockSummary who)
  else Contract.ofSummary fun _ _ => none

end Silmaril.Elf.Corpus.SqliteCallsABI
