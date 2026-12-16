module

public import Silmaril.Compiler.C.CLifting.LLVM
public import Silmaril.Machine.MachineIR.Profiles.Thms
import Silmaril.Proofs.Compiler.C.CLifting.Bridge.Agreement

/-! # Agreement on four selected GCC and Clang SQLite forms

C2 and the LLVM forms use the same register arguments and SSA observations
as the independently fetched x86 code. All three returning functions frame
the caller's private state. The mutex theorem concerns one jump and the
finite returns admitted by the external monitor. -/

public section
namespace Silmaril.Compiler.C.CLifting.Bridge

open Silmaril.Compiler.C.CLifting Silmaril.Compile.C.Sem Silmaril.Machine.MachineIR
open Silmaril.SSA.SimpleProfiles Silmaril.SSA.SQLite
open Silmaril.X86 (Word)
open Silmaril.Machine.MachineIR.Profiles (heap)

variable {W E : Type} (src dst : Silmaril.SSA.SimpleProfiles.Span) (G : Grants) (m : CallsABI.Model W E)
variable (k : Nat) (env : C1.Env) (s : State) {pc v : Word}

/-- The version constant, including both executable return observations. -/
theorem version
    (code : X86.Ext.Loaded s.memory s.cpu.core.rip (Leaves.bytes Leaves.versionTable))
    (slot : Leaves.saved s = some pc) :
    ∃ t, Leaves.Returns s t 2 pc 3054001 ∧ t.memory = s.memory ∧
      let r := (t.cpu.core.read .rax).setWidth 32
      (versionBody.tree ()).value = r ∧
      LLVMLifting.Examples.sqlite3_libversion_number.body.eval src dst G (heap s.memory) m () = some r ∧
      C2.callFn Query.version.prog (k+6) Query.version.sym [] env = .ok (.scalar r.toInt, env) :=
  Proofs.Compiler.C.CLifting.Bridge.version src dst G m k env s code slot

/-- Only the non-null branch requires field bytes, permissions or an LLVM object. -/
theorem length
    (code : X86.Ext.Loaded s.memory s.cpu.core.rip (Leaves.bytes SQLite.lengthTest))
    (slot : Leaves.saved s = some pc) (read : Leaves.lengthResult s = some v)
    (agree : SameField env.mem G (heap s.memory) (s.cpu.core.read .rdi) 24)
    (safe : s.cpu.core.read .rdi ≠ 0#64 → LLVMLifting.Ready src .i32 (s.cpu.core.read .rdi) 24 .eight) :
    ∃ t, Leaves.Returns s t (Leaves.lengthSteps s) pc v ∧ t.memory = s.memory ∧
      let p := s.cpu.core.read .rdi
      let r := (t.cpu.core.read .rax).setWidth 32
      (lengthBody.tree (p, ())).runMem G (heap s.memory) = some (r, heap t.memory) ∧
      LLVMLifting.Examples.sqlite3_str_length.body.eval src dst G (heap s.memory) m (p, ()) =
        some (r, heap t.memory) ∧
      C2.callFn lengthProg (k+10) lengthSym [.scalar p.toNat] env = .ok (.scalar r.toInt, env) :=
  Proofs.Compiler.C.CLifting.Bridge.length src dst G m k env s code slot read agree safe

/-- A snapshot followed by a store. The input may overlap the output. -/
theorem size
    (code : X86.Ext.Loaded s.memory s.cpu.core.rip (Leaves.bytes Leaves.sizeTable))
    (slot : Leaves.saved s = some pc)
    (read : X86.Ext.loadN s.memory (s.cpu.core.read .rdi + 24) 8 = some v)
    (write : s.memory.Permitted .write (s.cpu.core.read .rsi).toNat 8)
    (text : Leaves.protectedSpan (s.cpu.core.read .rsi) s.cpu.core.rip 10)
    (stack : Leaves.protectedSpan (s.cpu.core.read .rsi) (s.cpu.core.read .rsp) 8)
    (ok : CopyReady env.mem G (heap s.memory) (s.cpu.core.read .rdi) (s.cpu.core.read .rsi))
    (rd : LLVMLifting.Ready src .i64 (s.cpu.core.read .rdi) 24 .eight)
    (wr : LLVMLifting.Ready dst .i64 (s.cpu.core.read .rsi) 0 .eight) :
    ∃ t, Leaves.Returns s t 4 pc 0 ∧
      let p := s.cpu.core.read .rdi
      let out := s.cpu.core.read .rsi
      X86.Ext.Stored s.memory t.memory out.toNat (X86.Ext.leBytes v 8) ∧
      (fileSizeBody.tree (p, out, ())).runMem G (heap s.memory) = some (0#32, heap t.memory) ∧
      LLVMLifting.Examples.memjrnlFileSize.body.eval src dst G (heap s.memory) m (p, out, ()) =
        some (0#32, heap t.memory) ∧
      C2.callFn sizeProg (k+15) sizeSym [.scalar p.toNat, .scalar out.toNat] env =
        .ok (.scalar 0, copyResult env out v) :=
  Proofs.Compiler.C.CLifting.Bridge.size src dst G m k env s code slot read write text stack ok rd wr

/-- A jump to the PLT. All return statements concern the given monitor. -/
theorem enter (c : LockWrapper mutexProg enterSym) (bias : Word)
    (atEntry : s.cpu.core.rip = bias + 0x15590)
    (code : X86.Ext.Loaded s.memory s.cpu.core.rip SQLite.mutexEnter.bytes)
    (addr : MutexAddress (s.cpu.core.read .rdi))
    (resolve : Word → Option External.Symbol) (hidden : State → Nat → Prop) (handle : Option Word)
    (w : External.World) (after : Profiles.Boundary) (who : Nat) (ev : External.Event) :
    let target := Profiles.atLock bias s
    let model := Profiles.monitor resolve hidden handle
    let p := s.cpu.core.read .rdi
    let tr := [(External.Symbol.lock, who, ev)]
    let call := c.openCall model env p (w, target) tr () after
    X86.Str9FsXN.step s.legacy = some target.legacy ∧
      (call ↔ (enterBody.tree (p, ())).runCalls model (w, target) tr () after) ∧
      (call ↔ LLVMLifting.Examples.pthreadMutexEnter.body.eval src dst G (heap s.memory) model
        (p, ()) (w, target) tr () after) ∧
      (call ↔ External.Lift resolve (hidden target) handle w target after.2 .lock who ev after.1) :=
  Proofs.Compiler.C.CLifting.Bridge.enter src dst G env s c bias atEntry code addr resolve hidden handle w after who ev

end Silmaril.Compiler.C.CLifting.Bridge
