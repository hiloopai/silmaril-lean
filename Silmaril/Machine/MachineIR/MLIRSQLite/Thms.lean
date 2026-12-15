module

public import Silmaril.Machine.MachineIR.MLIRSQLite.Defs
public import Silmaril.Machine.Region.X86.SqliteStrLength.Thms
public import Silmaril.SSA.MLIR.SQLite.Thms
import Silmaril.Proofs.Machine.MachineIR.MLIRSQLite.Leaves

/-! Native machine observations for four SQLite 3.54.1 functions.
An executable byte mapping is always a hypothesis. -/

public section
namespace Silmaril.Machine.MachineIR.MLIRSQLite

open Silmaril.X86 (Word)
open Silmaril.SSA.SimpleProfiles
open Silmaril.SSA.SQLite

/-- The shared little-endian profile agrees with x86 on a granted window. -/
theorem read_word {m g h t p off} (hr : Readable m g h t p off) :
    X86.Ext.loadN m (p + BitVec.ofNat 64 off) (byteCount t) =
      some ((load h t (p.toNat + off)).setWidth 64) :=
  Proofs.read_word hr

open Silmaril.Machine.Region.X86.SqliteStrLength in
/-- The unique first return agrees with MLIR on EAX and preserves memory.
Only a non-null argument requires any agreement on pointed bytes. -/
theorem length_return {s : X86.MState} (g : Grants) (h : Heap)
    (image : X86.Ext.Loaded s.memory s.core.rip code) (stack : ReturnSlot s)
    (data : pointer s ≠ 0#64 → Readable s.memory g h .i32 (pointer s) 24) :
    ∃ t, X86.FnContract.FirstReturn X86.Open.isa s t ∧ t.memory = s.memory ∧
      (MLIR.SQLite.run MLIR.SQLite.strLength 3 (.cons (pointer s) .nil)).runMem g h =
        some (some (.cons ((t.core.read .rax).setWidth 32) .nil), h) :=
  Proofs.length_return g h image stack data

/-- The version query returns through the saved slot in two fetched steps. -/
theorem version_return (s : State) (ret : Word) (slot : saved s ret)
    (loaded : X86.Ext.Loaded s.memory s.cpu.core.rip versionCode) :
    ∃ t : State, Execution.run X86.Str9FsXN.step 2 s.legacy = some t.legacy ∧
      t.cpu.core.rip = ret ∧ t.cpu.core.read .rsp = s.cpu.core.read .rsp + 8 ∧
      t.memory = s.memory ∧
      MLIR.SQLite.Pure.version.run .nil = .ok (.ok ((t.cpu.core.read .rax).setWidth 32)) :=
  Proofs.version_return s ret slot loaded

/-- Both sides write the same snapshot at RSI and return zero. The machine
write frames all other bytes. No separation of the two data windows is needed. -/
theorem size_return (s : State) (ret : Word) (g : Grants) (h : Heap)
    (slot : saved s ret) (image : X86.Ext.Loaded s.memory s.cpu.core.rip sizeCode)
    (data : Readable s.memory g h .i64 (s.cpu.core.read .rdi) 24) (safe : OutputSafe s g) :
    let p := s.cpu.core.read .rdi
    let out := s.cpu.core.read .rsi
    let v : Word := load h .i64 (p.toNat + 24)
    ∃ t : State, Execution.run X86.Str9FsXN.step 4 s.legacy = some t.legacy ∧
      t.cpu.core.rip = ret ∧ t.cpu.core.read .rsp = s.cpu.core.read .rsp + 8 ∧
      t.cpu.core.read .rax = 0 ∧ X86.Ext.Stored s.memory t.memory out.toNat (X86.Ext.leBytes v 8) ∧
      (MLIR.SQLite.run MLIR.SQLite.fileSize 1 (.cons p (.cons out .nil))).runMem g h =
        some (some (.cons 0#32 .nil), store h .i64 out.toNat v) :=
  Proofs.size_return s ret g h slot image data safe

/-- The machine jumps to the PLT without pushing a return address. Under
the given handler, MLIR issues the corresponding foreign call with RDI.
This proves no PLT resolution, lock acquisition or return from pthreads. -/
theorem mutex_at_plt {W E} (bias : Word) (s : State) (pc : s.cpu.core.rip = bias + 0x15590)
    (loaded : s.memory.fetchBytes s.cpu.core.rip.toNat 5 = some SQLite.mutexEnter.bytes)
    (m : CallsABI.Model W E) (w w' : W) (tr : List E) :
    let target : State := { s with cpu := { s.cpu with core := { s.cpu.core with rip := bias + 0xfae0 } } }
    X86.Str9FsXN.step s.legacy = some target.legacy ∧
      ((MLIR.SQLite.run MLIR.SQLite.mutexEnter 1 (.cons (s.cpu.core.read .rdi) .nil)).runCalls
        m w tr (some .nil) w' ↔ ∃ r, CallsABI.lockSite.call m (target.cpu.core.read .rdi, ()) w tr r w') := by
  intro target
  simp only [target, X86.State.read]
  exact ⟨SQLite.mutexEnter_fetched bias s pc loaded,
    MLIR.SQLite.mutexEnter_calls m (s.cpu.core.read .rdi) w w' tr⟩

/-- Both the canonical and independent listing decoders accept these rows. -/
theorem rows_checked :
    [versionMov, sizeLoad, sizeStore, zeroRow, retRow].all
      (fun r => validate r.bytes r.op && legacyRow r) = true := by decide +kernel

/-- A valid MOV with the wrong displacement cannot stand for the source load. -/
theorem wrong_field_rejected : validate [0x48, 0x8b, 0x47, 0x10] sizeLoad.op = false :=
  by decide +kernel

end Silmaril.Machine.MachineIR.MLIRSQLite
