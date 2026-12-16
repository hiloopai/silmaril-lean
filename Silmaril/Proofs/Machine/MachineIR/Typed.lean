module

public import Silmaril.Machine.MachineIR.Typed.Defs
public import Silmaril.Machine.MachineIR.Profiles.Validate
public import Silmaril.SSA.SQLite.LLVMLifting.Examples.Thms
public import Silmaril.SSA.MLIR.SQLite.Thms

public section
namespace Silmaril.Proofs.Machine.MachineIR.Typed
open Silmaril.Machine.MachineIR
open Silmaril.Machine.MachineIR.Typed
open Silmaril.SSA
open Silmaril.SSA.SQLite
open Silmaril.SSA.SQLite.CallsABI
open Silmaril.X86 (Word Reg)

theorem object_spec {s o r tag ext x block} (h : object? s o r tag ext = some (x, block)) :
    o.origin r = some x ∧ o.space r = 0 ∧ o.view x tag = true ∧ ext.valid ∧
    x.within o.live block ext ∧ x.address block = (s.cpu.core.read r).toNat := by
  simp [object?, Option.bind_eq_some_iff] at h
  grind

theorem args_abi {b ls s o} (f : Leaf) (e : Entry f b ls s o) :
    Profiles.readArgs s f.required.self.sig.erase.params X86.sysv64.intArgRegs =
      some (Nominal.eraseArgs f.required.self.sig.params (e.args f)) := by
  cases f <;> simp [Leaf.required, Nominal.Examples.enter, Entry.args, Nominal.eraseArgs,
    Nominal.Sig.erase, Nominal.Ty.erase, X86.sysv64] <;> rfl

private theorem ready {s o r tag size x block} {ty : CallsABI.Ty} {off : Nat}
    (h : object? s o r tag ⟨size, 8⟩ = some (x, block))
    (offset : off = 0 ∨ off = 24) (sizeOK : off + SimpleProfiles.byteCount ty ≤ size) :
    LLVMLifting.Ready ⟨(s.cpu.core.read r).toNat, size⟩ ty (s.cpu.core.read r) off .eight := by
  obtain ⟨_, _, _, _, ⟨_, low, bound, sz, align⟩, eq⟩ := object_spec h
  have a := Nat.mod_eq_zero_of_dvd align
  have n : 0 < SimpleProfiles.byteCount ty := by cases ty <;> decide
  simp only [Nominal.Location.address] at eq a
  unfold LLVMLifting.Ready LLVMLifting.Inbounds LLVMLifting.Fits SimpleProfiles.Span.covers
  change _ ∧ _ ∧ ((s.cpu.core.read r).toNat + off) % 8 = 0
  dsimp only at sz a ⊢
  omega

theorem length_ready {b ls s o} (e : Entry .length b ls s o) (hn : s.cpu.core.read .rdi ≠ 0) :
    LLVMLifting.Ready ⟨(s.cpu.core.read .rdi).toNat, 32⟩ .i32 (s.cpu.core.read .rdi) 24 .eight := by
  have h := e.allowed
  simp only [access, hn, ↓reduceIte, Option.any_eq_true] at h
  obtain ⟨⟨x, block⟩, hr, _⟩ := h
  exact ready hr (.inr rfl) (by decide)

theorem size_ready {b ls s o} (e : Entry .size b ls s o) :
    LLVMLifting.Ready ⟨(s.cpu.core.read .rdi).toNat, 80⟩ .i64 (s.cpu.core.read .rdi) 24 .eight ∧
    LLVMLifting.Ready ⟨(s.cpu.core.read .rsi).toNat, 8⟩ .i64 (s.cpu.core.read .rsi) 0 .eight := by
  have h := e.allowed
  simp only [access, Option.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨x, block⟩, hr, _, ⟨y, dst⟩, hw, _⟩ := h
  exact ⟨ready hr (.inr rfl) (by decide), ready hw (.inl rfl) (by decide)⟩

theorem journal_member {b ls s o} (e : Entry .size b ls s o) :
    ∃ x block, o.origin .rdi = some x ∧ o.asJournal x = true ∧
      (x.member 24).within o.live block ⟨8, 8⟩ ∧
      (x.member 24).allocation = x.allocation ∧
      ((x.member 24).pointer block "sqlite3_int64").bits.toNat = (s.cpu.core.read .rdi).toNat + 24 := by
  have h := e.allowed
  simp only [access, Option.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨x, block⟩, hr, ⟨⟨_, castOK⟩, _⟩, _⟩ := h
  obtain ⟨orig, _, _, _, root, addr⟩ := object_spec hr
  refine ⟨x, block, orig, castOK, ?_⟩
  rw [← addr]
  exact Nominal.member_within _ root (by decide +kernel)

theorem mutex_member {b ls s o} (e : Entry .enter b ls s o) :
    ∃ x block, o.origin .rdi = some x ∧
      (x.member 0).within o.live block Nominal.Examples.mutexLayout.extent ∧
      (x.member 0).allocation = x.allocation ∧
      ((x.member 0).pointer block "pthread_mutex_t").bits = s.cpu.core.read .rdi := by
  have h := e.allowed
  simp only [access, Option.any_eq_true] at h
  obtain ⟨⟨x, block⟩, hr, _⟩ := h
  obtain ⟨orig, _, _, _, root, addr⟩ := object_spec hr
  obtain ⟨member, bits⟩ := Nominal.Examples.first_field root
  refine ⟨x, block, orig, member, rfl, bits.trans ?_⟩
  change BitVec.ofNat 64 (x.address block) = _
  rw [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem length_views {b ls s o} (e : Entry .length b ls s o) (g : SimpleProfiles.Grants)
    {W E} (m : CallsABI.Model W E) {pc v : Word}
    (code : X86.Ext.Loaded s.memory s.cpu.core.rip (Leaves.bytes Machine.MachineIR.SQLite.lengthTest))
    (slot : Leaves.saved s = some pc) (read : Leaves.lengthResult s = some v)
    (rd : s.cpu.core.read .rdi ≠ 0 → SimpleProfiles.Allowed g.reads .i32 (s.cpu.core.read .rdi) 24) :
    let p := s.cpu.core.read .rdi
    let h := Profiles.heap s.memory
    ∃ t, Leaves.Returns s t (Leaves.lengthSteps s) pc v ∧ t.memory = s.memory ∧
      LLVMLifting.Examples.sqlite3_str_length.body.eval ⟨p.toNat, 32⟩ ⟨0, 0⟩ g h m (p, ()) =
        some ((t.cpu.core.read .rax).setWidth 32, Profiles.heap t.memory) ∧
      (MLIR.SQLite.run MLIR.SQLite.strLength 3 (.cons p .nil)).runMem g h =
        some (some (.cons ((t.cpu.core.read .rax).setWidth 32) .nil), Profiles.heap t.memory) := by
  obtain ⟨t, ret, mem, eq⟩ := Profiles.length_profile s g code slot read rd
  refine ⟨t, ret, mem, ?_, ?_⟩
  · erw [LLVMLifting.Examples.length_eval _ _ _ _ _ _ (length_ready e), ← SimpleProfiles.length_tree]
    exact eq
  · erw [MLIR.SQLite.strLength_ssa _ 0, SimpleProfiles.runMem_bind, eq]
    rfl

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
      LLVMLifting.Examples.memjrnlFileSize.body.eval ⟨p.toNat, 80⟩ ⟨out.toNat, 8⟩ g h m (p, out, ()) =
        some ((t.cpu.core.read .rax).setWidth 32, Profiles.heap t.memory) ∧
      (MLIR.SQLite.run MLIR.SQLite.fileSize 1 (.cons p (.cons out .nil))).runMem g h =
        some (some (.cons ((t.cpu.core.read .rax).setWidth 32) .nil), Profiles.heap t.memory) := by
  obtain ⟨t, ret, mem, eq⟩ := Profiles.size_profile s g code slot read write text stack rd wr
  obtain ⟨r, w⟩ := size_ready e
  refine ⟨t, ret, mem, ?_, ?_⟩
  · erw [LLVMLifting.Examples.fileSize_eval _ _ _ _ _ _ _ r w, ← SimpleProfiles.fileSize_tree]
    exact eq
  · erw [MLIR.SQLite.fileSize_ssa _ _ 0, SimpleProfiles.runMem_bind, eq]
    rfl

theorem version_views (s : State) (g : SimpleProfiles.Grants) {W E} (m : CallsABI.Model W E) {pc : Word}
    (code : X86.Ext.Loaded s.memory s.cpu.core.rip (Leaves.bytes Leaves.versionTable))
    (slot : Leaves.saved s = some pc) :
    ∃ t, Leaves.Returns s t 2 pc 3054001 ∧ t.memory = s.memory ∧
      LLVMLifting.Examples.sqlite3_libversion_number.body.eval ⟨0, 0⟩ ⟨0, 0⟩ g
        (Profiles.heap s.memory) m () = some ((t.cpu.core.read .rax).setWidth 32) ∧
      MLIR.SQLite.Pure.version.run .nil = .ok (.ok ((t.cpu.core.read .rax).setWidth 32)) := by
  obtain ⟨t, ret, mem, eq⟩ := Profiles.version_profile s code slot
  refine ⟨t, ret, mem, ?_, ?_⟩
  · rw [ret.2.2.2.1]; exact LLVMLifting.Examples.version_eval ..
  · rw [MLIR.SQLite.version_ssa, eq]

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
    (∃ x block, o.origin .rdi = some x ∧ (x.member 0).within o.live block Nominal.Examples.mutexLayout.extent ∧
      ((e.lock.call m ((x.member 0).pointer block "pthread_mutex_t", ())).bind
        (fun _ => .ret ()) (w, target) tr () after ↔ lift)) ∧
    (LLVMLifting.Examples.pthreadMutexEnter.body.eval ⟨p.toNat, 40⟩ ⟨0, 0⟩ ⟨[], []⟩
      (Profiles.heap s.memory) m (p, ()) (w, target) tr () after ↔ lift) ∧
    ((MLIR.SQLite.run MLIR.SQLite.mutexEnter 1 (.cons p .nil)).runCalls
      m (w, target) tr (some .nil) after ↔ lift) := by
  intro target m tr p lift
  obtain ⟨jump, eq⟩ := Profiles.enter_profile bias s pc code resolve hidden handle w after who ev
  rw [SimpleProfiles.enter_tree] at eq
  refine ⟨jump, ?_, ?_, ?_⟩
  · obtain ⟨x, block, orig, member, _, bits⟩ := mutex_member e
    refine ⟨x, block, orig, member, ?_⟩
    change ((Nominal.Examples.site.call m _).bind (fun _ => .ret ())) (w, target) tr () after ↔ lift
    erw [Nominal.Examples.first_field_call]
    change (x.pointer block "sqlite3_mutex").bits = p at bits
    rw [bits]
    exact eq
  · erw [LLVMLifting.Examples.enter_eval]
    exact eq
  · erw [MLIR.SQLite.mutexEnter_calls, ← SimpleProfiles.enter_effects]
    exact eq

end Silmaril.Proofs.Machine.MachineIR.Typed
