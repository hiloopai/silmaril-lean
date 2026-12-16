module

public import Silmaril.Machine.MachineIR.Typed.Packets
public import Silmaril.Machine.MachineIR.Profiles.Validate
public import Silmaril.SSA.SQLite.LLVMLifting.Examples.Thms
public import Silmaril.SSA.MLIR.SQLite.Thms
public import Silmaril.SSA.SimpleProfiles.Nominal.Thms

import Silmaril.Proofs.Machine.MachineIR.Typed

/-! Reconstructing typed SQLite entries preserves the register ABI and
checks physical LLVM object conditions. The common SSA observations
give equality of x86, LLVM and MLIR results for the indicated fragments. -/

public section
namespace Silmaril.Machine.MachineIR.Typed
open Silmaril.SSA
open Silmaril.SSA.SQLite
open Silmaril.SSA.SQLite.CallsABI
open Silmaril.X86 (Word Reg)

open Silmaril.SSA.SimpleProfiles.Nominal (Origin)

theorem canonical (f : Leaf) : Fits f f.required f.layouts := by
  cases f <;> decide +kernel

/-- Missing metadata or a mismatch with the nominal body cannot yield an entry. -/
theorem recover_iff (f : Leaf) (b : Nominal.Body) (ls : Nominal.LayoutEnv) (s : State) (o : Objects) :
    (recover? f b ls s o).isSome = true ↔ Fits f b ls ∧ access f s o = true := by
  unfold recover?
  split <;> simp_all

/-- A supplied nominal site retains the exact completed import check,
significant bits, actor, trace and frame after erasure. -/
theorem call_iff {b : Nominal.Body} (site : Nominal.Site b)
    (args : site.decl.sig.Args) (res : site.decl.sig.Ret)
    (resolve : Word → Option External.Symbol) (hidden : State → Nat → Prop) (handle : Option Word)
    (before after : Profiles.Boundary) (sym : External.Symbol) (who : Nat) (ev : External.Event) :
    site.call (Profiles.monitor resolve hidden handle) args before [(sym, who, ev)] res after ↔
      site.decl.erase = Profiles.prototype sym ∧
      Profiles.readArgs before.2 site.decl.sig.erase.params X86.sysv64.intArgRegs =
        some (Nominal.eraseArgs site.decl.sig.params args) ∧
      Nominal.eraseRet site.decl.sig.result res = Profiles.readReply after.2 site.decl.sig.erase.result ∧
      External.Lift resolve (hidden before.2) handle before.1 before.2 after.2 sym who ev after.1 :=
  Profiles.site_iff site.erase _ _ resolve hidden handle before after sym who ev

/-- Every argument packet is checked in SysV order against the original signature. -/
theorem bindings_abi (f : Leaf) :
    f.bindings.map Prod.fst = X86.sysv64.intArgRegs.take f.required.self.sig.params.length ∧
    f.bindings.map (fun a => Nominal.Ty.ptr a.2.tag) = f.required.self.sig.params := by
  cases f <;> exact ⟨rfl, rfl⟩

/-- A successful packet check preserves provenance and metadata as well as bits. -/
theorem packet_spec {u : Snapshot} {f d s r spec}
    (ok : u.matches f d s) (arg : (r, spec) ∈ f.bindings) :
    ∃ p : Nominal.DataPtr Nat spec.tag, u.packets r = some p.voidPtr ∧
      p.bits = s.cpu.core.read r ∧ p.valid d u.ctx spec :=
  Proofs.Machine.MachineIR.Typed.packet_spec ok arg

/-- Bind a shared origin to the supplied register identity, space, offset and access checks. -/
theorem bound_spec {s o r tag allow x} (ok : bound s o r tag allow = true)
    (seen : o.os.origin tag (s.cpu.core.read r) = some x) :
    o.space r = 0 ∧ o.origin r = some (x.loc.allocation, x.loc.offset) ∧ allow x = true :=
  Proofs.Machine.MachineIR.Typed.bound_spec ok seen

/-- Reconstruction at an admitted prototype recovers the erased SysV argument tuple. -/
theorem args_abi {b ls s o} (f : Leaf) (e : Entry f b ls s o) :
    Profiles.readArgs s f.required.self.sig.erase.params X86.sysv64.intArgRegs =
      some (Nominal.eraseArgs f.required.self.sig.params (e.args f)) :=
  Proofs.Machine.MachineIR.Typed.args_abi f e

/-- Derive inbounds, no wrap and eight-byte alignment on the non-null arm. -/
theorem length_ready {b ls s o} (e : Entry .length b ls s o) (hn : s.cpu.core.read .rdi ≠ 0) :
    LLVMLifting.Ready ⟨(s.cpu.core.read .rdi).toNat, 32⟩ .i32 (s.cpu.core.read .rdi) 24 .eight :=
  Proofs.Machine.MachineIR.Typed.length_ready e hn

/-- The two authorized objects need not be distinct allocations. -/
theorem size_ready {b ls s o} (e : Entry .size b ls s o) :
    LLVMLifting.Ready ⟨(s.cpu.core.read .rdi).toNat, 80⟩ .i64 (s.cpu.core.read .rdi) 24 .eight ∧
    LLVMLifting.Ready ⟨(s.cpu.core.read .rsi).toNat, 8⟩ .i64 (s.cpu.core.read .rsi) 0 .eight :=
  Proofs.Machine.MachineIR.Typed.size_ready e

/-- The two live views retain their register bindings, cast and access rights. -/
theorem size_origins {b ls s o} (e : Entry .size b ls s o) :
    ∃ x y : Origin,
      o.os.origin "MemJournal" (s.cpu.core.read .rdi) = some x ∧
      o.os.origin "sqlite_int64" (s.cpu.core.read .rsi) = some y ∧
      o.origin .rdi = some (x.loc.allocation, x.loc.offset) ∧
      o.origin .rsi = some (y.loc.allocation, y.loc.offset) ∧
      header o (s.cpu.core.read .rdi) x = true ∧ o.asJournal x.loc = true ∧
      o.read (x.loc.member 24) 8 = true ∧ o.write y.loc 8 = true ∧ Compatible x y :=
  Proofs.Machine.MachineIR.Typed.size_origins e

/-- The nested field keeps the identity of the explicitly authorized journal. -/
theorem journal_member {b ls s o} (e : Entry .size b ls s o) :
    ∃ x : Origin, o.origin .rdi = some (x.loc.allocation, x.loc.offset) ∧
      header o (s.cpu.core.read .rdi) x = true ∧ o.asJournal x.loc = true ∧
      (x.loc.member 24).within o.os.live x.block ⟨8, 8⟩ ∧
      (x.loc.member 24).allocation = x.loc.allocation ∧
      ((x.loc.member 24).pointer x.block "sqlite3_int64").bits.toNat = (s.cpu.core.read .rdi).toNat + 24 :=
  Proofs.Machine.MachineIR.Typed.journal_member e

/-- The projected first member keeps its identity and its address in RDI. -/
theorem mutex_member {b ls s o} (e : Entry .enter b ls s o) :
    ∃ x : Origin, o.origin .rdi = some (x.loc.allocation, x.loc.offset) ∧
      (x.loc.member 0).within o.os.live x.block Nominal.Examples.mutexLayout.extent ∧
      (x.loc.member 0).allocation = x.loc.allocation ∧
      ((x.loc.member 0).pointer x.block "pthread_mutex_t").bits = s.cpu.core.read .rdi :=
  Proofs.Machine.MachineIR.Typed.mutex_member e

/-- Pure x86, LLVM and MLIR return the same value. -/
theorem version_views (s : State) (g : SimpleProfiles.Grants) {W E} (m : CallsABI.Model W E) {pc : Word}
    (code : X86.Ext.Loaded s.memory s.cpu.core.rip (Leaves.bytes Leaves.versionTable))
    (slot : Leaves.saved s = some pc) :
    ∃ t, Leaves.Returns s t 2 pc 3054001 ∧ t.memory = s.memory ∧
      (SimpleProfiles.Nominal.versionProgram.pureResult ()).bits = (t.cpu.core.read .rax).setWidth 32 ∧
      LLVMLifting.Examples.sqlite3_libversion_number.body.eval ⟨0, 0⟩ ⟨0, 0⟩ g
        (Profiles.heap s.memory) m () = some ((t.cpu.core.read .rax).setWidth 32) ∧
      MLIR.SQLite.Pure.version.run .nil = .ok (.ok ((t.cpu.core.read .rax).setWidth 32)) :=
  Proofs.Machine.MachineIR.Typed.version_views s g m code slot

/-- Rewrite the nominal memory result, including refusal if byte grants fail. -/
theorem length_erase {b ls s o} (e : Entry .length b ls s o) (g : SimpleProfiles.Grants)
    (h : SimpleProfiles.Heap) :
    SimpleProfiles.Nominal.lengthProgram.memoryResult o.os g (e.args .length) h =
      ((SimpleProfiles.lengthBody.tree (s.cpu.core.read .rdi, ())).runMem g h).map
        (fun (v, h') => (⟨v⟩, h')) :=
  Proofs.Machine.MachineIR.Typed.length_erase e g h

/-- Rewrite the nominal memory result, including refusal if byte grants fail. -/
theorem size_erase {b ls s o} (e : Entry .size b ls s o) (g : SimpleProfiles.Grants)
    (h : SimpleProfiles.Heap) :
    SimpleProfiles.Nominal.fileProgram.memoryResult o.os g e.journalArgs h =
      ((SimpleProfiles.fileSizeBody.tree (s.cpu.core.read .rdi, s.cpu.core.read .rsi, ())).runMem g h).map
        (fun (v, h') => (⟨v⟩, h')) :=
  Proofs.Machine.MachineIR.Typed.size_erase e g h

/-- Both IR interpreters return EAX and the entire unchanged projected heap. -/
theorem length_views {b ls s o} (e : Entry .length b ls s o) (g : SimpleProfiles.Grants)
    {W E} (m : CallsABI.Model W E) {pc v : Word}
    (code : X86.Ext.Loaded s.memory s.cpu.core.rip (Leaves.bytes Machine.MachineIR.SQLite.lengthTest))
    (slot : Leaves.saved s = some pc) (read : Leaves.lengthResult s = some v)
    (rd : s.cpu.core.read .rdi ≠ 0 → SimpleProfiles.Allowed g.reads .i32 (s.cpu.core.read .rdi) 24) :
    let p := s.cpu.core.read .rdi
    let h := Profiles.heap s.memory
    ∃ t, Leaves.Returns s t (Leaves.lengthSteps s) pc v ∧ t.memory = s.memory ∧
      SimpleProfiles.Nominal.lengthProgram.memoryResult o.os g (e.args .length) h =
        some (⟨(t.cpu.core.read .rax).setWidth 32⟩, Profiles.heap t.memory) ∧
      LLVMLifting.Examples.sqlite3_str_length.body.eval ⟨p.toNat, 32⟩ ⟨0, 0⟩ g h m (p, ()) =
        some ((t.cpu.core.read .rax).setWidth 32, Profiles.heap t.memory) ∧
      (MLIR.SQLite.run MLIR.SQLite.strLength 3 (.cons p .nil)).runMem g h =
        some (some (.cons ((t.cpu.core.read .rax).setWidth 32) .nil), Profiles.heap t.memory) :=
  Proofs.Machine.MachineIR.Typed.length_views e g m code slot read rd

/-- LLVM, MLIR and x86 agree on the output, return value and projected heap. -/
theorem size_views {b ls s o} (e : Entry .size b ls s o) (g : SimpleProfiles.Grants)
    {W E} (m : CallsABI.Model W E) {pc v : Word}
    (code : X86.Ext.Loaded s.memory s.cpu.core.rip (Leaves.bytes Leaves.sizeTable))
    (slot : Leaves.saved s = some pc)
    (read : X86.Ext.loadN s.memory (s.cpu.core.read .rdi + 24) 8 = some v)
    (write : s.memory.Permitted .write (s.cpu.core.read .rsi).toNat 8)
    (text : Leaves.protectedSpan (s.cpu.core.read .rsi) s.cpu.core.rip 10)
    (stack : Leaves.protectedSpan (s.cpu.core.read .rsi) (s.cpu.core.read .rsp) 8)
    (rd : SimpleProfiles.Allowed g.reads .i64 (s.cpu.core.read .rdi) 24)
    (wr : SimpleProfiles.Allowed g.writes .i64 (s.cpu.core.read .rsi) 0) :
    let p := s.cpu.core.read .rdi
    let out := s.cpu.core.read .rsi
    let h := Profiles.heap s.memory
    ∃ t, Leaves.Returns s t 4 pc 0 ∧ X86.Ext.Stored s.memory t.memory out.toNat (X86.Ext.leBytes v 8) ∧
      SimpleProfiles.Nominal.fileProgram.memoryResult o.os g e.journalArgs h =
        some (⟨(t.cpu.core.read .rax).setWidth 32⟩, Profiles.heap t.memory) ∧
      LLVMLifting.Examples.memjrnlFileSize.body.eval ⟨p.toNat, 80⟩ ⟨out.toNat, 8⟩ g h m (p, out, ()) =
        some ((t.cpu.core.read .rax).setWidth 32, Profiles.heap t.memory) ∧
      (MLIR.SQLite.run MLIR.SQLite.fileSize 1 (.cons p (.cons out .nil))).runMem g h =
        some (some (.cons ((t.cpu.core.read .rax).setWidth 32) .nil), Profiles.heap t.memory) :=
  Proofs.Machine.MachineIR.Typed.size_views e g m code slot read write text stack rd wr

/-- Compare the typed call, LLVM and MLIR at the actual PLT boundary, retaining the lock event. -/
theorem enter_views {b ls s o} (e : Entry .enter b ls s o) (bias : Word)
    (pc : s.cpu.core.rip = bias + 0x15590)
    (code : X86.Ext.Loaded s.memory s.cpu.core.rip Machine.MachineIR.SQLite.mutexEnter.bytes)
    (resolve : Word → Option External.Symbol) (hidden : State → Nat → Prop) (handle : Option Word)
    (w : External.World) (after : Profiles.Boundary) (who : Nat) (ev : External.Event) :
    let target := Profiles.atLock bias s
    let m := Profiles.monitor resolve hidden handle
    let tr := [(External.Symbol.lock, who, ev)]
    let p := s.cpu.core.read .rdi
    let lift := External.Lift resolve (hidden target) handle w target after.2 .lock who ev after.1
    X86.Str9FsXN.step s.legacy = some target.legacy ∧
    (∃ x : Origin, o.origin .rdi = some (x.loc.allocation, x.loc.offset) ∧
      (x.loc.member 0).within o.os.live x.block Nominal.Examples.mutexLayout.extent ∧
      ((e.lock.call m ((x.loc.member 0).pointer x.block "pthread_mutex_t", ())).bind
        (fun _ => .ret ()) (w, target) tr () after ↔ lift)) ∧
    (SimpleProfiles.Nominal.enterProgram.helperResult (fun _ => o.os) m (e.args .enter)
      (w, target) tr () after ↔ lift) ∧
    (LLVMLifting.Examples.pthreadMutexEnter.body.eval ⟨p.toNat, 40⟩ ⟨0, 0⟩ ⟨[], []⟩
      (Profiles.heap s.memory) m (p, ()) (w, target) tr () after ↔ lift) ∧
    ((MLIR.SQLite.run MLIR.SQLite.mutexEnter 1 (.cons p .nil)).runCalls
      m (w, target) tr (some .nil) after ↔ lift) :=
  Proofs.Machine.MachineIR.Typed.enter_views e bias pc code resolve hidden handle w after who ev

end Silmaril.Machine.MachineIR.Typed
