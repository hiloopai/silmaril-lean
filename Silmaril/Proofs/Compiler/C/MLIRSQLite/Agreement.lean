module

public import Silmaril.Compiler.C.MLIRSQLite.Defs

public section
namespace Silmaril.Compiler.C.MLIRSQLite.Proofs

open Compile.C.Sem CLifting
open Silmaril.Machine.MachineIR (State)
open Silmaril.Machine.MachineIR.MLIRSQLite
open Silmaril.Machine.Region.X86.SqliteStrLength (pointer code ReturnSlot)
open Silmaril.Machine.SQLite.LLVMLifting (SharedLength length_firstReturn)
open Silmaril.SSA.SimpleProfiles
open Silmaril.SSA.SQLite.CallsABI (Model)
open Silmaril.SSA.SQLite.CallsABI.Nominal (Location Block)
open Silmaril.SSA.SQLite.CallsABI.Nominal.Examples (sqliteMutexLayout)
open Silmaril.SSA.SQLite.LLVMLifting (Ready)
open Silmaril.X86 (Word)

variable {W E : Type} (m : Model W E) (k : Nat) (env : C1.Env)

theorem version (s : State) (ret : Word) (src dst : Span) (g : Grants) (h : Heap)
    (slot : saved s ret) (image : X86.Ext.Loaded s.memory s.cpu.core.rip versionCode) :
    ∃ t, VersionAgrees s t ret k env src dst g h m := by
  obtain ⟨t, steps, pc, sp, mem, mlir⟩ := version_return s ret slot image
  have bits : (t.cpu.core.read .rax).setWidth 32 = 3054001#32 :=
    Except.ok.inj (Except.ok.inj (mlir.symm.trans MLIR.SQLite.Pure.version_run))
  refine ⟨t, steps, pc, sp, mem, bits, ?_, ?_, mlir, bits.symm⟩
  · rw [bits]
    exact versionCall k env
  · rw [bits]
    exact SSA.SQLite.LLVMLifting.Examples.version_eval src dst g h m

theorem length {s : X86.MState} {obj : Span} {g : Grants} {h : Heap}
    (image : X86.Ext.Loaded s.memory s.core.rip code) (slot : ReturnSlot s)
    (data : SharedLength s obj g h) (field : SameField env.mem g h (pointer s) 24) :
    ∃ t, LengthAgrees s t k env obj g h m := by
  obtain ⟨t, ret, v, llvm, bits, mem⟩ := length_firstReturn m image slot data
  obtain ⟨u, ssa, call⟩ := lengthCall k env g h (pointer s) field
  have both := SSA.SQLite.LLVMLifting.Examples.length_eval obj obj g h m (pointer s)
    (fun nonnull => (data nonnull).1)
  erw [← length_tree, ssa, llvm] at both
  have same := congrArg Prod.fst (Option.some.inj both)
  change v = u at same
  subst u
  refine ⟨t, v, ret, bits, mem, call, llvm, ?_, ssa⟩
  erw [MLIR.SQLite.strLength_ssa (pointer s) 0, runMem_bind, ssa]
  rfl

theorem size (s : State) (ret : Word) {src dst : Span} {g : Grants} {h : Heap}
    (slot : saved s ret) (image : X86.Ext.Loaded s.memory s.cpu.core.rip sizeCode)
    (data : Readable s.memory g h .i64 (s.cpu.core.read .rdi) 24) (safe : OutputSafe s g)
    (read : Ready src .i64 (s.cpu.core.read .rdi) 24 .eight)
    (write : Ready dst .i64 (s.cpu.core.read .rsi) 0 .eight)
    (copy : CopyReady env.mem g h (s.cpu.core.read .rdi) (s.cpu.core.read .rsi)) :
    ∃ t, SizeAgrees s t ret k env src dst g h m := by
  obtain ⟨t, steps, pc, sp, bits, mem, mlir⟩ := size_return s ret g h slot image data safe
  obtain ⟨ssa, call⟩ := sizeCall k env g h _ _ copy
  refine ⟨t, steps, pc, sp, bits, mem, call, ?_, mlir, ssa⟩
  exact (SSA.SQLite.LLVMLifting.Examples.fileSize_eval src dst g h m _ _ read write).trans ssa

private theorem mutexAddress {Id} {x : Location Id} {live block}
    (root : x.within live block sqliteMutexLayout.extent) :
    MutexAddress (x.pointer block "sqlite3_mutex").bits := by
  obtain ⟨_, pos, bound, size, aligned⟩ := root
  change x.offset + 40 ≤ block.size at size
  change 8 ∣ block.base + x.offset at aligned
  have address : (x.pointer block "sqlite3_mutex").bits.toNat = block.base + x.offset := by
    change (BitVec.ofNat 64 (block.base + x.offset)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · intro zero
    rw [zero] at address
    change 0 = block.base + x.offset at address
    omega
  · erw [address]
    exact Nat.mod_eq_zero_of_dvd aligned
  · erw [address]
    omega

theorem enter {Id} (bias : Word) (s : State) (src dst : Span) (g : Grants) (h : Heap)
    (pc : s.cpu.core.rip = bias + 0x15590)
    (image : X86.Ext.Loaded s.memory s.cpu.core.rip Machine.MachineIR.SQLite.mutexEnter.bytes)
    {x : Location Id} {live block} (root : x.within live block sqliteMutexLayout.extent)
    (arg : (x.pointer block "sqlite3_mutex").bits = s.cpu.core.read .rdi) :
    EnterAgrees s bias k env x block src dst g h m := by
  obtain ⟨c, symbol⟩ := enterCertificate.2
  simp only [EnterAgrees, X86.State.read]
  have member := (SSA.SQLite.CallsABI.Nominal.Examples.first_field root).2.trans arg
  refine ⟨Machine.MachineIR.SQLite.mutexEnter_fetched bias s pc image, member,
    enterUnsupported k env _, c, symbol, ?_⟩
  intro w tr w'
  let p := s.cpu.core.read .rdi
  have address : MutexAddress p := (congrArg MutexAddress arg).mp (mutexAddress root)
  have mlir := (MLIR.SQLite.Nominal.lock_projection root m w w' tr).2
  erw [arg] at mlir
  have ssa := (enter_effects m p w tr w').trans
    ((MLIR.SQLite.mutexEnter_calls m p w w' tr).symm.trans mlir)
  refine ⟨?_, ?_, mlir, ssa⟩
  · exact (c.sound m env p w w' tr).trans ((and_iff_right address).trans ssa)
  · erw [SSA.SQLite.LLVMLifting.Examples.enter_eval]
    exact ssa

end Silmaril.Compiler.C.MLIRSQLite.Proofs
