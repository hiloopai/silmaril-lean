module

public import Silmaril.Machine.MachineIR.Typed.Packets
public import Silmaril.Machine.MachineIR.Profiles.Validate
public import Silmaril.SSA.SQLite.LLVMLifting.Examples.Thms
public import Silmaril.SSA.MLIR.SQLite.Thms
public import Silmaril.SSA.SimpleProfiles.Nominal.Thms

public section
namespace Silmaril.Proofs.Machine.MachineIR.Typed
open Silmaril.Machine.MachineIR
open Silmaril.Machine.MachineIR.Typed
open Silmaril.SSA
open Silmaril.SSA.SQLite
open Silmaril.SSA.SQLite.CallsABI
open Silmaril.X86 (Word Reg)

open Silmaril.SSA.SimpleProfiles.Nominal (Origin nChar endpoint sizeOut mutex cell_member first_identity)

theorem packet_spec {u : Snapshot} {f d s r spec}
    (ok : u.matches f d s) (arg : (r, spec) ∈ f.bindings) :
    ∃ p : Nominal.DataPtr Nat spec.tag, u.packets r = some p.voidPtr ∧
      p.bits = s.cpu.core.read r ∧ p.valid d u.ctx spec := by
  have h := List.all_eq_true.mp ok.2 _ arg
  cases seen : u.packets r with
  | none => simp [seen] at h
  | some q =>
    simp only [seen, Option.any_some, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h.2
    have same := (Nominal.reconstruct_spec d u.ctx spec q a).mp ha
    exact ⟨a.val, congrArg some same.symm, (congrArg Nominal.DataPtr.bits same).trans h.1, a.property⟩

theorem bound_spec {s o r tag allow x} (ok : bound s o r tag allow = true)
    (seen : o.os.origin tag (s.cpu.core.read r) = some x) :
    o.space r = 0 ∧ o.origin r = some (x.loc.allocation, x.loc.offset) ∧ allow x = true := by
  simpa [bound, seen, and_assoc] using ok

theorem args_abi {b ls s o} (f : Leaf) (e : Entry f b ls s o) :
    Profiles.readArgs s f.required.self.sig.erase.params X86.sysv64.intArgRegs =
      some (Nominal.eraseArgs f.required.self.sig.params (e.args f)) := by
  cases f <;> simp [Leaf.required, SimpleProfiles.Nominal.version, SimpleProfiles.Nominal.length,
    Nominal.Examples.enter, Entry.args, Nominal.eraseArgs, Nominal.Sig.erase, Nominal.Ty.erase,
    X86.sysv64] <;> rfl

private theorem ready {p : Word} {size x os} {ty : CallsABI.Ty} {off : Nat}
    {schema : SimpleProfiles.Nominal.Schema} {tag : SimpleProfiles.Nominal.Ptr schema}
    (h : Origin.valid (s := schema) x os tag ⟨size, 8⟩ p)
    (offset : off = 0 ∨ off = 24) (sizeOK : off + SimpleProfiles.byteCount ty ≤ size) :
    LLVMLifting.Ready ⟨p.toNat, size⟩ ty p off .eight := by
  obtain ⟨_, _, _, _, eq, _, low, hi, sz, align⟩ := h
  have a := Nat.mod_eq_zero_of_dvd align
  have n : 0 < SimpleProfiles.byteCount ty := by cases ty <;> decide
  simp only [Nominal.Location.address] at eq a
  unfold LLVMLifting.Ready LLVMLifting.Inbounds LLVMLifting.Fits SimpleProfiles.Span.covers
  change _ ∧ _ ∧ (p.toNat + off) % 8 = 0
  dsimp only at sz a ⊢
  omega

private theorem length_live {b ls s o} (e : Entry .length b ls s o) (hn : s.cpu.core.read .rdi ≠ 0) :
    nChar.live o.os (s.cpu.core.read .rdi) := by
  have h := e.allowed
  simp only [access, hn, ↓reduceIte, Bool.and_eq_true] at h
  exact h.1

private theorem size_live {b ls s o} (e : Entry .size b ls s o) :
    endpoint.live o.os (s.cpu.core.read .rdi) ∧ sizeOut.live o.os (s.cpu.core.read .rsi) := by
  have h := e.allowed
  simp only [access, Bool.and_eq_true] at h
  exact h.1

theorem length_ready {b ls s o} (e : Entry .length b ls s o) (hn : s.cpu.core.read .rdi ≠ 0) :
    LLVMLifting.Ready ⟨(s.cpu.core.read .rdi).toNat, 32⟩ .i32 (s.cpu.core.read .rdi) 24 .eight := by
  obtain ⟨_, _, valid, _⟩ := cell_member nChar o.os _ (length_live e hn)
  exact ready valid (.inr rfl) (by decide)

theorem size_ready {b ls s o} (e : Entry .size b ls s o) :
    LLVMLifting.Ready ⟨(s.cpu.core.read .rdi).toNat, 80⟩ .i64 (s.cpu.core.read .rdi) 24 .eight ∧
    LLVMLifting.Ready ⟨(s.cpu.core.read .rsi).toNat, 8⟩ .i64 (s.cpu.core.read .rsi) 0 .eight := by
  obtain ⟨_, _, hr, _⟩ := cell_member endpoint o.os _ (size_live e).1
  obtain ⟨_, _, hw, _⟩ := cell_member sizeOut o.os _ (size_live e).2
  exact ⟨ready hr (.inr rfl) (by decide), ready hw (.inl rfl) (by decide)⟩

theorem size_origins {b ls s o} (e : Entry .size b ls s o) :
    ∃ x y : Origin,
      o.os.origin "MemJournal" (s.cpu.core.read .rdi) = some x ∧
      o.os.origin "sqlite_int64" (s.cpu.core.read .rsi) = some y ∧
      o.origin .rdi = some (x.loc.allocation, x.loc.offset) ∧
      o.origin .rsi = some (y.loc.allocation, y.loc.offset) ∧
      header o (s.cpu.core.read .rdi) x = true ∧ o.asJournal x.loc = true ∧
      o.read (x.loc.member 24) 8 = true ∧ o.write y.loc 8 = true ∧ Compatible x y := by
  obtain ⟨x, hx, _⟩ := cell_member endpoint o.os _ (size_live e).1
  obtain ⟨y, hy, _⟩ := cell_member sizeOut o.os _ (size_live e).2
  have h := e.allowed
  simp only [access, Bool.and_eq_true] at h
  obtain ⟨_, xp, pair⟩ := bound_spec h.2 hx
  simp only [Bool.and_eq_true] at pair
  obtain ⟨_, yp, ok⟩ := bound_spec pair.2 hy
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨x, y, hx, hy, xp, yp, pair.1.1.1, pair.1.1.2, pair.1.2, ok⟩

theorem journal_member {b ls s o} (e : Entry .size b ls s o) :
    ∃ x : Origin, o.origin .rdi = some (x.loc.allocation, x.loc.offset) ∧
      header o (s.cpu.core.read .rdi) x = true ∧ o.asJournal x.loc = true ∧
      (x.loc.member 24).within o.os.live x.block ⟨8, 8⟩ ∧
      (x.loc.member 24).allocation = x.loc.allocation ∧
      ((x.loc.member 24).pointer x.block "sqlite3_int64").bits.toNat = (s.cpu.core.read .rdi).toNat + 24 := by
  obtain ⟨x, seen, _, member, ident, bits⟩ := cell_member endpoint o.os _ (size_live e).1
  obtain ⟨y, _, hy, _, orig, _, view, castOK, _⟩ := size_origins e
  cases Option.some.inj (seen.symm.trans hy)
  exact ⟨x, orig, view, castOK, member, ident, bits⟩

theorem mutex_member {b ls s o} (e : Entry .enter b ls s o) :
    ∃ x : Origin, o.origin .rdi = some (x.loc.allocation, x.loc.offset) ∧
      (x.loc.member 0).within o.os.live x.block Nominal.Examples.mutexLayout.extent ∧
      (x.loc.member 0).allocation = x.loc.allocation ∧
      ((x.loc.member 0).pointer x.block "pthread_mutex_t").bits = s.cpu.core.read .rdi := by
  have h := e.allowed
  simp only [access, Bool.and_eq_true] at h
  obtain ⟨x, _, seen, _, valid, _⟩ := first_identity mutex o.os _ h.1
  obtain ⟨_, _, _, _, addr, root⟩ := valid
  obtain ⟨member, bits⟩ := Nominal.Examples.first_field root
  refine ⟨x, (bound_spec h.2 seen).2.1, member, rfl, bits.trans ?_⟩
  change BitVec.ofNat 64 (x.loc.address x.block) = _
  rw [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem length_erase {b ls s o} (e : Entry .length b ls s o) (g : SimpleProfiles.Grants)
    (h : SimpleProfiles.Heap) :
    SimpleProfiles.Nominal.lengthProgram.memoryResult o.os g (e.args .length) h =
      ((SimpleProfiles.lengthBody.tree (s.cpu.core.read .rdi, ())).runMem g h).map
        (fun (v, h') => (⟨v⟩, h')) := by
  change (SimpleProfiles.Nominal.runMemory o.os g
    (SimpleProfiles.Nominal.lengthProgram.tree (s.cpu.core.read .rdi, ())) h).map _ = _
  erw [SimpleProfiles.Nominal.length_checked _ _ _ _ (length_live e), ← SimpleProfiles.length_tree]
  rfl

theorem size_erase {b ls s o} (e : Entry .size b ls s o) (g : SimpleProfiles.Grants)
    (h : SimpleProfiles.Heap) :
    SimpleProfiles.Nominal.fileProgram.memoryResult o.os g e.journalArgs h =
      ((SimpleProfiles.fileSizeBody.tree (s.cpu.core.read .rdi, s.cpu.core.read .rsi, ())).runMem g h).map
        (fun (v, h') => (⟨v⟩, h')) := by
  change (SimpleProfiles.Nominal.runMemory o.os g
    (SimpleProfiles.Nominal.fileProgram.tree (s.cpu.core.read .rdi, s.cpu.core.read .rsi, ())) h).map _ = _
  erw [SimpleProfiles.Nominal.file_checked _ _ _ _ _ (size_live e).1 (size_live e).2, ← SimpleProfiles.fileSize_tree]
  rfl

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
        some (some (.cons ((t.cpu.core.read .rax).setWidth 32) .nil), Profiles.heap t.memory) := by
  obtain ⟨t, ret, mem, eq⟩ := Profiles.length_profile s g code slot read rd
  refine ⟨t, ret, mem, ?_, ?_, ?_⟩
  · erw [length_erase e g, eq]
    rfl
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
      SimpleProfiles.Nominal.fileProgram.memoryResult o.os g e.journalArgs h =
        some (⟨(t.cpu.core.read .rax).setWidth 32⟩, Profiles.heap t.memory) ∧
      LLVMLifting.Examples.memjrnlFileSize.body.eval ⟨p.toNat, 80⟩ ⟨out.toNat, 8⟩ g h m (p, out, ()) =
        some ((t.cpu.core.read .rax).setWidth 32, Profiles.heap t.memory) ∧
      (MLIR.SQLite.run MLIR.SQLite.fileSize 1 (.cons p (.cons out .nil))).runMem g h =
        some (some (.cons ((t.cpu.core.read .rax).setWidth 32) .nil), Profiles.heap t.memory) := by
  obtain ⟨t, ret, mem, eq⟩ := Profiles.size_profile s g code slot read write text stack rd wr
  obtain ⟨r, w⟩ := size_ready e
  refine ⟨t, ret, mem, ?_, ?_, ?_⟩
  · erw [size_erase e g, eq]
    rfl
  · erw [LLVMLifting.Examples.fileSize_eval _ _ _ _ _ _ _ r w, ← SimpleProfiles.fileSize_tree]
    exact eq
  · erw [MLIR.SQLite.fileSize_ssa _ _ 0, SimpleProfiles.runMem_bind, eq]
    rfl

theorem version_views (s : State) (g : SimpleProfiles.Grants) {W E} (m : CallsABI.Model W E) {pc : Word}
    (code : X86.Ext.Loaded s.memory s.cpu.core.rip (Leaves.bytes Leaves.versionTable))
    (slot : Leaves.saved s = some pc) :
    ∃ t, Leaves.Returns s t 2 pc 3054001 ∧ t.memory = s.memory ∧
      (SimpleProfiles.Nominal.versionProgram.pureResult ()).bits = (t.cpu.core.read .rax).setWidth 32 ∧
      LLVMLifting.Examples.sqlite3_libversion_number.body.eval ⟨0, 0⟩ ⟨0, 0⟩ g
        (Profiles.heap s.memory) m () = some ((t.cpu.core.read .rax).setWidth 32) ∧
      MLIR.SQLite.Pure.version.run .nil = .ok (.ok ((t.cpu.core.read .rax).setWidth 32)) := by
  obtain ⟨t, ret, mem, eq⟩ := Profiles.version_profile s code slot
  refine ⟨t, ret, mem, eq, ?_, ?_⟩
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
    (∃ x : Origin, o.origin .rdi = some (x.loc.allocation, x.loc.offset) ∧
      (x.loc.member 0).within o.os.live x.block Nominal.Examples.mutexLayout.extent ∧
      ((e.lock.call m ((x.loc.member 0).pointer x.block "pthread_mutex_t", ())).bind
        (fun _ => .ret ()) (w, target) tr () after ↔ lift)) ∧
    (SimpleProfiles.Nominal.enterProgram.helperResult (fun _ => o.os) m (e.args .enter)
      (w, target) tr () after ↔ lift) ∧
    (LLVMLifting.Examples.pthreadMutexEnter.body.eval ⟨p.toNat, 40⟩ ⟨0, 0⟩ ⟨[], []⟩
      (Profiles.heap s.memory) m (p, ()) (w, target) tr () after ↔ lift) ∧
    ((MLIR.SQLite.run MLIR.SQLite.mutexEnter 1 (.cons p .nil)).runCalls
      m (w, target) tr (some .nil) after ↔ lift) := by
  intro target m tr p lift
  obtain ⟨jump, eq⟩ := Profiles.enter_profile bias s pc code resolve hidden handle w after who ev
  rw [SimpleProfiles.enter_tree] at eq
  refine ⟨jump, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, orig, member, _, bits⟩ := mutex_member e
    refine ⟨x, orig, member, ?_⟩
    change ((Nominal.Examples.site.call m _).bind (fun _ => .ret ())) (w, target) tr () after ↔ lift
    erw [Nominal.Examples.first_field_call]
    change (x.loc.pointer x.block "sqlite3_mutex").bits = p at bits
    rw [bits]
    exact eq
  · have ha := e.allowed
    simp only [access, Bool.and_eq_true] at ha
    change SimpleProfiles.Nominal.runHelpers (fun _ => o.os) m
      (SimpleProfiles.Nominal.enterProgram.tree (p, ())) (w, target) tr () after ↔ lift
    erw [SimpleProfiles.Nominal.enter_checked, ← SimpleProfiles.enter_effects]
    exact (and_iff_right ha.1).trans eq
  · erw [LLVMLifting.Examples.enter_eval]
    exact eq
  · erw [MLIR.SQLite.mutexEnter_calls, ← SimpleProfiles.enter_effects]
    exact eq

end Silmaril.Proofs.Machine.MachineIR.Typed
