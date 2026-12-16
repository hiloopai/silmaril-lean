module

public import Silmaril.Compiler.C.MLIRSQLite.Defs
import Silmaril.Proofs.Compiler.C.MLIRSQLite.Agreement

/-! Four combined comparisons on shared inputs. Code fetches can be
discharged using the ELF placement theorem. Caller memory, provenance
and the external pthread contract are separate inputs. -/

public section
namespace Silmaril.Compiler.C.MLIRSQLite

open Compile.C.Sem CLifting
open Silmaril.Machine.MachineIR (State)
open Silmaril.Machine.MachineIR.MLIRSQLite
open Silmaril.Machine.Region.X86.SqliteStrLength (pointer code ReturnSlot)
open Silmaril.Machine.SQLite.LLVMLifting (SharedLength)
open Silmaril.SSA.SimpleProfiles
open Silmaril.SSA.SQLite.CallsABI (Model)
open Silmaril.SSA.SQLite.CallsABI.Nominal (Location)
open Silmaril.SSA.SQLite.CallsABI.Nominal.Examples (sqliteMutexLayout)
open Silmaril.SSA.SQLite.LLVMLifting (Ready)
open Silmaril.X86 (Word)

variable {W E : Type} (m : Model W E) (k : Nat) (env : C1.Env)

open MLIR.SQLite.ImportLLVM SSA.SQLite.LLVMLifting in
/-- All eight constant queries in the C lowering have matching LLVM,
ordered MLIR and intrinsic SSA values. This rule has no x86 premise. -/
theorem queries (q : Query) (src dst : Span) (g : Grants) (h : Heap) :
    ∃ l, q.llvm.body = .constant l q.bits ∧
      (SSA.SQLite.LLVMLifting.Body.constant l q.bits).eval src dst g h m () = some q.bits ∧
      C2.callFn q.prog (k+6) q.sym [] env = .ok (.scalar q.bits.toInt, env) ∧
      (MLIR.SQLite.run (translate [] (.constant l q.bits) trivial).cfg 1 .nil).value =
        some (.cons q.bits .nil) ∧
      ((literalBody q.bits).tree ()).value = q.bits := by
  obtain ⟨l, form, llvm, call⟩ := (queryLLVM src dst g h m q k env).2.2
  exact ⟨l, form, llvm, call, rfl, rfl⟩

/-- Version number returned in EAX, independent of data memory. -/
theorem version (s : State) (ret : Word) (src dst : Span) (g : Grants) (h : Heap)
    (slot : saved s ret) (image : X86.Ext.Loaded s.memory s.cpu.core.rip versionCode) :
    ∃ t, VersionAgrees s t ret k env src dst g h m :=
  Proofs.version m k env s ret src dst g h slot image

/-- The guarded unsigned read gives the bits of the signed C return. -/
theorem length {s : X86.MState} {obj : Span} {g : Grants} {h : Heap}
    (image : X86.Ext.Loaded s.memory s.core.rip code) (slot : ReturnSlot s)
    (data : SharedLength s obj g h) (field : SameField env.mem g h (pointer s) 24) :
    ∃ t, LengthAgrees s t k env obj g h m :=
  Proofs.length m k env image slot data field

/-- Copy the signed journal size through the output pointer and return zero. -/
theorem size (s : State) (ret : Word) {src dst : Span} {g : Grants} {h : Heap}
    (slot : saved s ret) (image : X86.Ext.Loaded s.memory s.cpu.core.rip sizeCode)
    (data : Readable s.memory g h .i64 (s.cpu.core.read .rdi) 24) (safe : OutputSafe s g)
    (read : Ready src .i64 (s.cpu.core.read .rdi) 24 .eight)
    (write : Ready dst .i64 (s.cpu.core.read .rsi) 0 .eight)
    (copy : CopyReady env.mem g h (s.cpu.core.read .rdi) (s.cpu.core.read .rsi)) :
    ∃ t, SizeAgrees s t ret k env src dst g h m :=
  Proofs.size m k env s ret slot image data safe read write copy

/-- The projected member gives the argument at the tail transfer. Only the
open semantics describe pthread effects, for every world and finite trace. -/
theorem enter {Id} (bias : Word) (s : State) (src dst : Span) (g : Grants) (h : Heap)
    (pc : s.cpu.core.rip = bias + 0x15590)
    (image : X86.Ext.Loaded s.memory s.cpu.core.rip Machine.MachineIR.SQLite.mutexEnter.bytes)
    {x : Location Id} {live block} (root : x.within live block sqliteMutexLayout.extent)
    (arg : (x.pointer block "sqlite3_mutex").bits = s.cpu.core.read .rdi) :
    EnterAgrees s bias k env x block src dst g h m :=
  Proofs.enter m k env bias s src dst g h pc image root arg

end Silmaril.Compiler.C.MLIRSQLite
