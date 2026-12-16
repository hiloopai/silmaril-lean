module

public import Silmaril.Machine.MachineIR.Profiles.Defs
public import Silmaril.Machine.MachineIR.Profiles.Imports
public import Silmaril.Machine.MachineIR.Leaves.Thms
public import Silmaril.SSA.SimpleProfiles.Thms
public import Silmaril.Formats.Sqlite.ABI.Layout.Defs
public import Silmaril.Prelude.LayoutTree.Traversal.Defs
import Silmaril.Proofs.Machine.MachineIR.Profiles

/-! Agreement between independently fetched x86 and the shared λ_iter
bodies. Storage, access permissions and external call effects are separate. -/

public section
namespace Silmaril.Machine.MachineIR.Profiles
open Silmaril.X86 (Word)
open Silmaril.Process (Memory)
open Silmaril.SSA
open Silmaril.SSA.SQLite.CallsABI renaming Ty → Scalar
open Silmaril.SSA.SQLite.CallsABI (Site Env)

open Silmaril.SqliteABI in
/-- Identify the field and the source object layout in the SQLite ABI catalogue. -/
theorem length_layout : (layoutOf (V35401.Struct .str)).toPair = (32, 8) ∧
    ((treeOf (V35401.Struct .str)).leafAt? [4]).map
      (fun f => (f.path.getLast?, f.id, f.offset)) = some (some (.name "nChar"), .scalar .unsignedInt, 24) :=
  by decide +kernel

/-- Any successful machine load projects to the corresponding little-endian scalar. -/
theorem load_scalar (ty : Scalar) {m : Memory} {addr v : Word}
    (h : X86.Ext.loadN m addr (SimpleProfiles.byteCount ty) = some v) :
    SimpleProfiles.load (heap m) ty addr.toNat = v.setWidth ty.width :=
  Proofs.Machine.MachineIR.Profiles.load_scalar ty h

/-- The *entire* projected heap agrees with the simple memory profile after the store. -/
theorem store_word {m m' : Memory} {a : Nat} {v : Word}
    (stored : X86.Ext.Stored m m' a (X86.Ext.leBytes v 8)) :
    heap m' = SimpleProfiles.store (heap m) .i64 a v :=
  Proofs.Machine.MachineIR.Profiles.store_word stored

/-- A pure version function with unchanged memory. -/
theorem version_profile (s : State) {pc : Word}
    (code : X86.Ext.Loaded s.memory s.cpu.core.rip (Leaves.bytes Leaves.versionTable))
    (slot : Leaves.saved s = some pc) :
    ∃ t, Leaves.Returns s t 2 pc 3054001 ∧ t.memory = s.memory ∧
      (SimpleProfiles.versionBody.tree ()).value = (t.cpu.core.read .rax).setWidth 32 :=
  Proofs.Machine.MachineIR.Profiles.version_profile s code slot

/-- Null requires no input permission. Otherwise the two interpreters read the same bytes. -/
theorem length_profile (s : State) (g : SimpleProfiles.Grants) {pc v : Word}
    (code : X86.Ext.Loaded s.memory s.cpu.core.rip (Leaves.bytes Machine.MachineIR.SQLite.lengthTest))
    (slot : Leaves.saved s = some pc) (read : Leaves.lengthResult s = some v)
    (grant : s.cpu.core.read .rdi ≠ 0 → SimpleProfiles.Allowed g.reads .i32 (s.cpu.core.read .rdi) 24) :
    ∃ t, Leaves.Returns s t (Leaves.lengthSteps s) pc v ∧ t.memory = s.memory ∧
      (SimpleProfiles.lengthBody.tree (s.cpu.core.read .rdi, ())).runMem g (heap s.memory) =
        some ((t.cpu.core.read .rax).setWidth 32, heap t.memory) :=
  Proofs.Machine.MachineIR.Profiles.length_profile s g code slot read grant

/-- An output can overlap the input. Both interpreters load the size before writing. -/
theorem size_profile (s : State) (g : SimpleProfiles.Grants) {pc v : Word}
    (code : X86.Ext.Loaded s.memory s.cpu.core.rip (Leaves.bytes Leaves.sizeTable))
    (slot : Leaves.saved s = some pc) (read : X86.Ext.loadN s.memory (s.cpu.core.read .rdi + 24) 8 = some v)
    (write : s.memory.Permitted .write (s.cpu.core.read .rsi).toNat 8)
    (text : Leaves.protectedSpan (s.cpu.core.read .rsi) s.cpu.core.rip 10)
    (stack : Leaves.protectedSpan (s.cpu.core.read .rsi) (s.cpu.core.read .rsp) 8)
    (rd : SimpleProfiles.Allowed g.reads .i64 (s.cpu.core.read .rdi) 24)
    (wr : SimpleProfiles.Allowed g.writes .i64 (s.cpu.core.read .rsi) 0) :
    ∃ t, Leaves.Returns s t 4 pc 0 ∧
      X86.Ext.Stored s.memory t.memory (s.cpu.core.read .rsi).toNat (X86.Ext.leBytes v 8) ∧
      (SimpleProfiles.fileSizeBody.tree (s.cpu.core.read .rdi, s.cpu.core.read .rsi, ())).runMem g
        (heap s.memory) = some ((t.cpu.core.read .rax).setWidth 32, heap t.memory) :=
  Proofs.Machine.MachineIR.Profiles.size_profile s g code slot read write text stack rd wr

/-- A monitored call has the exact admitted foreign prototype, argument bits, reply and event. -/
theorem site_iff {env : Env} (site : Site env) (args : site.decl.sig.Args) (res : site.decl.sig.Ret)
    (resolve : Word → Option External.Symbol) (hidden : State → Nat → Prop) (handle : Option Word)
    (before after : Boundary) (sym : External.Symbol) (who : Nat) (ev : External.Event) :
    site.call (monitor resolve hidden handle) args before [(sym, who, ev)] res after ↔
      site.decl = prototype sym ∧
      readArgs before.2 site.decl.sig.params X86.sysv64.intArgRegs = some args ∧
      res = readReply after.2 site.decl.sig.result ∧
      External.Lift resolve (hidden before.2) handle before.1 before.2 after.2 sym who ev after.1 :=
  Proofs.Machine.MachineIR.Profiles.site_iff site args res resolve hidden handle before after sym who ev

/-- A PLT jump followed by a completed lock. The wrapper discards only the status. -/
theorem enter_profile (bias : Word) (s : State)
    (pc : s.cpu.core.rip = bias + 0x15590)
    (code : X86.Ext.Loaded s.memory s.cpu.core.rip Machine.MachineIR.SQLite.mutexEnter.bytes)
    (resolve : Word → Option External.Symbol) (hidden : State → Nat → Prop) (handle : Option Word)
    (w : External.World) (after : Boundary) (who : Nat) (ev : External.Event) :
    X86.Str9FsXN.step s.legacy = some (atLock bias s).legacy ∧
      ((SimpleProfiles.enterBody.tree (s.cpu.core.read .rdi, ())).runCalls
        (monitor resolve hidden handle) (w, atLock bias s) [(.lock, who, ev)] () after ↔
        External.Lift resolve (hidden (atLock bias s)) handle w (atLock bias s) after.2
          .lock who ev after.1) :=
  Proofs.Machine.MachineIR.Profiles.enter_profile bias s pc code resolve hidden handle w after who ev

end Silmaril.Machine.MachineIR.Profiles
