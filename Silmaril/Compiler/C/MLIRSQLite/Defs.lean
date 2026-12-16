module

public import Silmaril.Compiler.C.CLifting.LLVM
public import Silmaril.SSA.MLIR.SQLite.ImportLLVM.Thms
public import Silmaril.Machine.MachineIR.MLIRSQLite.Thms
public import Silmaril.Machine.SQLite.LLVMLifting.Thms
public import Silmaril.SSA.MLIR.SQLite.Nominal.Thms

/-! Observable results of four SQLite 3.54.1 functions across C2, LLVM,
ordered MLIR, Neel Krishnaswami's intrinsic SSA and GCC x86-64.
Each predicate names executions of the existing interpreters. -/

@[expose] public section
namespace Silmaril.Compiler.C.MLIRSQLite

open Compile.C.Sem CLifting
open Silmaril.Machine.MachineIR (State)
open Silmaril.Machine.Region.X86.SqliteStrLength (pointer)
open Silmaril.SSA.SimpleProfiles
open Silmaril.SSA.SQLite.CallsABI (Model)
open Silmaril.SSA.SQLite.LLVMLifting
open Silmaril.SSA.SQLite.CallsABI.Nominal (Location Block)
open Silmaril.X86 (Word)

variable {W E : Type}

/-- C returns the signed interpretation of the exact EAX bits. -/
def VersionAgrees (s t : State) (ret : Word) (k : Nat) (env : C1.Env)
    (src dst : Span) (g : Grants) (h : Heap) (m : Model W E) : Prop :=
  let v := (t.cpu.core.read .rax).setWidth 32
  Machine.Execution.run X86.Str9FsXN.step 2 s.legacy = some t.legacy ∧
    t.cpu.core.rip = ret ∧ t.cpu.core.read .rsp = s.cpu.core.read .rsp + 8 ∧ t.memory = s.memory ∧
    v = 3054001#32 ∧
    C2.callFn Query.version.prog (k+6) Query.version.sym [] env = .ok (.scalar v.toInt, env) ∧
    Examples.sqlite3_libversion_number.body.eval src dst g h m () = some v ∧
    MLIR.SQLite.Pure.version.run .nil = .ok (.ok v) ∧ (versionBody.tree ()).value = v

/-- Only the selected path needs read permission. All three memory
representations are unchanged. -/
def LengthAgrees (s t : X86.MState) (k : Nat) (env : C1.Env)
    (obj : Span) (g : Grants) (h : Heap) (m : Model W E) : Prop :=
  let p := pointer s
  ∃ v : BitVec 32, X86.FnContract.FirstReturn X86.Open.isa s t ∧
    t.core.read .rax = v.setWidth 64 ∧ t.memory = s.memory ∧
    C2.callFn lengthProg (k+10) lengthSym [.scalar p.toNat] env = .ok (.scalar v.toInt, env) ∧
    Examples.sqlite3_str_length.body.eval obj obj g h m (p, ()) = some (v, h) ∧
    (MLIR.SQLite.run MLIR.SQLite.strLength 3 (.cons p .nil)).runMem g h = some (some (.cons v .nil), h) ∧
    (lengthBody.tree (p, ())).runMem g h = some (v, h)

/-- The snapshot determines each store. No agreement on unrelated bytes
between the three memory representations is needed. -/
def SizeAgrees (s t : State) (ret : Word) (k : Nat) (env : C1.Env)
    (src dst : Span) (g : Grants) (h : Heap) (m : Model W E) : Prop :=
  let p := s.cpu.core.read .rdi
  let out := s.cpu.core.read .rsi
  let v : Word := load h .i64 (p.toNat + 24)
  let after := store h .i64 out.toNat v
  Machine.Execution.run X86.Str9FsXN.step 4 s.legacy = some t.legacy ∧
    t.cpu.core.rip = ret ∧ t.cpu.core.read .rsp = s.cpu.core.read .rsp + 8 ∧
    t.cpu.core.read .rax = 0 ∧ X86.Ext.Stored s.memory t.memory out.toNat (X86.Ext.leBytes v 8) ∧
    C2.callFn sizeProg (k+15) sizeSym [.scalar p.toNat, .scalar out.toNat] env =
      .ok (.scalar 0, copyResult env out v) ∧
    Examples.memjrnlFileSize.body.eval src dst g h m (p, out, ()) = some (0#32, after) ∧
    (MLIR.SQLite.run MLIR.SQLite.fileSize 1 (.cons p (.cons out .nil))).runMem g h =
      some (some (.cons 0#32 .nil), after) ∧
    (fileSizeBody.tree (p, out, ())).runMem g h = some (0#32, after)

/-- Finite effects of the open C call, LLVM, MLIR, SSA and the nominal
contract on the embedded first member. Machine execution stops at the PLT. -/
def EnterAgrees {Id} (s : State) (bias : Word) (k : Nat) (env : C1.Env)
    (x : Location Id) (block : Block) (src dst : Span) (g : Grants) (h : Heap) (m : Model W E) : Prop :=
  let target : State := { s with cpu := { s.cpu with core := { s.cpu.core with rip := bias + 0xfae0 } } }
  let p := target.cpu.core.read .rdi
  let member := (x.member 0).pointer block "pthread_mutex_t"
  X86.Str9FsXN.step s.legacy = some target.legacy ∧ member.bits = p ∧
    C2.callFn mutexProg (k+14) enterSym [.scalar p.toNat] env =
      .error (.unsupported "call of the external function pthread_mutex_lock") ∧
    ∃ c : LockWrapper mutexProg enterSym, c.target = lockSym ∧ Signatures.lockTypes c ∧ ∀ w tr w',
      let effects := ∃ r, SSA.SQLite.CallsABI.Nominal.Examples.site.call m (member, ()) w tr r w'
      (c.openCall m env p w tr () w' ↔ effects) ∧
      (Examples.pthreadMutexEnter.body.eval src dst g h m (p, ()) w tr () w' ↔ effects) ∧
      ((MLIR.SQLite.run MLIR.SQLite.mutexEnter 1 (.cons p .nil)).runCalls m w tr (some .nil) w' ↔ effects) ∧
      ((enterBody.tree (p, ())).runCalls m w tr () w' ↔ effects)

end Silmaril.Compiler.C.MLIRSQLite
