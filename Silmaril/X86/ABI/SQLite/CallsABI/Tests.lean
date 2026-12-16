module

public import Silmaril.X86.ABI.SQLite.CallsABI.Thms
public import Silmaril.X86.ABI.SysV.Examples.Thms

/-! Return-packet tests. None of these fixtures executes a kernel or a library. -/

@[expose] public section
namespace Silmaril.SSA.SQLite.CallsABI.X64.Tests

open Silmaril.X86 (State Word)
open Silmaril.X86.ABI Silmaril.Machine.SystemV.Abi

def readDecl : Decl := ⟨.syscall 0, .linux64, ⟨[.i32, .ptr, .i64], some .i64⟩⟩
def readSite : Site [readDecl] := ⟨readDecl, by decide +kernel⟩

theorem catalogue_guard :
    linuxDecl? Linux.Native.read = some readDecl ∧ linuxDecl? Linux.Native.exit = none ∧
    linuxDecl? Linux.X32.read = none := by decide +kernel

/-- Set high bits in the selector and fd, and return -EINTR. -/
def before : State :=
  { SysV.Examples.WriteOnly.initial.machine.core with
    regs := fun r => match r with
      | .rax => 0x100000000 | .rdi => 0x100000003 | .rsi => 0x4000 | .rdx => 7 | _ => 0 }

def after : State :=
  { ((before.write .rax (-4)).write .rcx 1).write .r11 2 with rip := before.rip + 2 }

theorem observed_read :
    observeLinux? readSite before after = some ((3#32, 0x4000#64, 7#64, ()), -4#64) := by
  rfl

theorem rejected_read :
    (observeLinux? readSite (before.write .rax 1) after).isNone ∧
    (observeLinux? readSite before (after.write .r10 3)).isNone ∧
    (observeLinux? readSite before { after with rip := before.rip }).isNone := by decide +kernel

def wrongRead : Decl := { readDecl with sig := ⟨[.i32, .i64, .i64], some .i64⟩ }
def wrongSite : Site [wrongRead] := ⟨wrongRead, by decide +kernel⟩

theorem rejected_prototype : (observeLinux? wrongSite before after).isNone := by decide +kernel

/-- Use the native fixture's readable link and RDI. The nonzero high bits
of RAX do not change an int return. -/
def call : Ffi.Call := { SysV.Examples.WriteOnly.invocation with resultStorage := none }
def final : Ffi.State :=
  let st := SysV.Examples.WriteOnly.finish call call.initial.machine.memory
  { st with machine := { st.machine with core := st.machine.core.write .rax 0xffff000000000000 } }

def indirect : Decl := ⟨.indirect 0x400100, .sysv64, pthreadMutexLock.sig⟩
def indirectSite : Site [indirect] := ⟨indirect, by decide +kernel⟩
def unbound : Bindings := ⟨fun _ => none, fun _ => none⟩

def record : Summary indirect.sig Bool Word :=
  fun args _ => some ([args.1], 0#32, true)

def observed := observeSysV? indirectSite unbound call final

theorem checked_effects :
    agrees indirect.sig record (8192#64, ()) false [8192] true observed ∧
    ¬ agrees indirect.sig record (8192#64, ()) false [] true observed ∧
    ¬ agrees indirect.sig record (8192#64, ()) false [8192] false observed ∧
    ¬ agrees indirect.sig record (999#64, ()) false [999] true observed := by decide +kernel

theorem rejected_targets :
    (observeSysV? lockSite unbound call final).isNone ∧
    (observeSysV? indirectSite unbound { call with entry := 0x400102 } final).isNone := by
  decide +kernel

end Silmaril.SSA.SQLite.CallsABI.X64.Tests
