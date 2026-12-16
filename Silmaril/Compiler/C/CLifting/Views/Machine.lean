module

public import Silmaril.Compiler.C.CLifting.Views.Execution
public import Silmaril.Compiler.C.CLifting.Bridge.Thms

/-! Discharge the LLVM object guards using entry packets. An equality
with a register binds the input bits but supplies none of the metadata. -/

public section
namespace Silmaril.Compiler.C.CLifting.Views

open Compile.C.Sem Silmaril.Machine.MachineIR SSA.SimpleProfiles SSA.SQLite
open CallsABI.Nominal (PtrContext)
open Silmaril.Machine.MachineIR.Profiles (heap)
open X86 (Word)

variable {ctx : PtrContext Nat} {W E : Type} (G : Grants) (m : CallsABI.Model W E)
variable (k : Nat) (env : C1.Env) (s : State) {pc v : Word}

theorem length_fetched (x : Valid length ctx Nominal.lengthSpec) (rdi : x.val.bits = s.cpu.core.read .rdi)
    (code : X86.Ext.Loaded s.memory s.cpu.core.rip (Leaves.bytes SQLite.lengthTest))
    (slot : Leaves.saved s = some pc) (read : Leaves.lengthResult s = some v)
    (agree : SameField env.mem G (heap s.memory) (s.cpu.core.read .rdi) 24) :
    ∃ t, Leaves.Returns s t (Leaves.lengthSteps s) pc v ∧ t.memory = s.memory ∧
      let p := s.cpu.core.read .rdi
      let r := (t.cpu.core.read .rax).setWidth 32
      Nominal.lengthPacket ctx x.val.voidPtr G (heap s.memory) = some (r, heap t.memory) ∧
      LLVMLifting.Examples.sqlite3_str_length.body.eval ⟨p.toNat, 32⟩ ⟨0, 0⟩ G (heap s.memory) m (p, ()) =
        some (r, heap t.memory) ∧
      C2.callFn lengthProg (k+10) lengthSym [.scalar p.toNat] env = .ok (.scalar r.toInt, env) := by
  erw [Nominal.lengthPacket_eq ctx x.val x.property, ← length_tree, rdi]
  exact Bridge.length _ _ G m k env s code slot read agree (rdi ▸ length_ready x)

theorem size_fetched (f : Valid size ctx fileSpec) (j : Valid Nominal.fileSize.locals ctx journalSpec)
    (y : Valid Nominal.fileSize.locals ctx outputSpec)
    (bits : j.val.bits = f.val.bits) (origin : j.val.origin = f.val.origin)
    (rdi : f.val.bits = s.cpu.core.read .rdi) (rsi : y.val.bits = s.cpu.core.read .rsi)
    (code : X86.Ext.Loaded s.memory s.cpu.core.rip (Leaves.bytes Leaves.sizeTable))
    (slot : Leaves.saved s = some pc)
    (read : X86.Ext.loadN s.memory (s.cpu.core.read .rdi + 24) 8 = some v)
    (write : s.memory.Permitted .write (s.cpu.core.read .rsi).toNat 8)
    (text : Leaves.protectedSpan (s.cpu.core.read .rsi) s.cpu.core.rip 10)
    (stack : Leaves.protectedSpan (s.cpu.core.read .rsi) (s.cpu.core.read .rsp) 8)
    (ok : CopyReady env.mem G (heap s.memory) (s.cpu.core.read .rdi) (s.cpu.core.read .rsi)) :
    ∃ t, Leaves.Returns s t 4 pc 0 ∧
      let p := s.cpu.core.read .rdi
      let out := s.cpu.core.read .rsi
      X86.Ext.Stored s.memory t.memory out.toNat (X86.Ext.leBytes v 8) ∧
      sizePacket ctx f.val.voidPtr j.val.metadata y.val.voidPtr G (heap s.memory) =
        some (0#32, heap t.memory) ∧
      LLVMLifting.Examples.memjrnlFileSize.body.eval ⟨p.toNat, 80⟩ ⟨out.toNat, 8⟩ G (heap s.memory) m
        (p, out, ()) = some (0#32, heap t.memory) ∧
      C2.callFn sizeProg (k+15) sizeSym [.scalar p.toNat, .scalar out.toNat] env =
        .ok (.scalar 0, copyResult env out v) := by
  rw [size_eq f j y bits origin, rdi, rsi]
  exact Bridge.size _ _ G m k env s code slot read write text stack ok
    ((bits.trans rdi) ▸ journal_ready j) (rsi ▸ output_ready y)

theorem enter_fetched (c : LockWrapper mutexProg enterSym) (bias : Word)
    (atEntry : s.cpu.core.rip = bias + 0x15590)
    (code : X86.Ext.Loaded s.memory s.cpu.core.rip SQLite.mutexEnter.bytes)
    (resolve : Word → Option External.Symbol) (hidden : State → Nat → Prop) (handle : Option Word)
    (w : External.World) (after : Profiles.Boundary) (who : Nat) (ev : External.Event)
    (world : Profiles.Boundary → PtrContext Nat)
    (x : Valid Nominal.enter.locals (world (w, Profiles.atLock bias s)) mutexSpec)
    (y : Valid Nominal.enter.locals (world (w, Profiles.atLock bias s)) lockSpec)
    (bits : y.val.bits = x.val.bits) (origin : y.val.origin = x.val.origin)
    (rdi : x.val.bits = s.cpu.core.read .rdi) :
    let target := Profiles.atLock bias s
    let model := Profiles.monitor resolve hidden handle
    let p := s.cpu.core.read .rdi
    let tr := [(External.Symbol.lock, who, ev)]
    let call := c.openCall model env p (w, target) tr () after
    X86.Str9FsXN.step s.legacy = some target.legacy ∧
      (call ↔ enterPacket world model x.val.voidPtr y.val.metadata (w, target) tr () after) ∧
      (call ↔ LLVMLifting.Examples.pthreadMutexEnter.body.eval ⟨0, 0⟩ ⟨0, 0⟩ G (heap s.memory) model
        (p, ()) (w, target) tr () after) ∧
      (call ↔ External.Lift resolve (hidden target) handle w target after.2 .lock who ev after.1) := by
  dsimp only; rw [enter_eq world _ _ _ _ x y bits origin, rdi]
  exact Bridge.enter _ _ G env s c bias atEntry code (rdi ▸ mutex_address x)
    resolve hidden handle w after who ev

end Silmaril.Compiler.C.CLifting.Views
